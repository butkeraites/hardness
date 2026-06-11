"""Pydantic request/response models for the hardness API.

A request carries an optimization problem with interval-valued coefficients
(the same ``lb_A, ub_A, lb_b, ub_b`` shape sirom uses, so a sirom problem can be
scored directly) plus the set of candidate solutions to evaluate. Validators
reject malformed or oversized problems *before* any compute runs, turning
hostile or mistaken input into a clean ``422`` rather than a hang.
"""

from __future__ import annotations

import os
from enum import Enum
from typing import List, Optional

from pydantic import BaseModel, Field, model_validator

from .examples import EXAMPLE_REQUEST


def _env_int(name: str, default: int) -> int:
    """Read a positive int from the environment, falling back to ``default``."""
    raw = os.getenv(name)
    if raw is None:
        return default
    try:
        value = int(raw)
        return value if value > 0 else default
    except ValueError:
        return default


# Safety caps (env-overridable).
MAX_VARS = _env_int("HARDNESS_MAX_VARS", 200)
MAX_CONSTRAINTS = _env_int("HARDNESS_MAX_CONSTRAINTS", 500)
MAX_SOLUTIONS = _env_int("HARDNESS_MAX_SOLUTIONS", 200)
MAX_SCENARIOS = _env_int("HARDNESS_MAX_SCENARIOS", 100_000)
# The exact closed form is exponential in the number of *uncertain terms per
# constraint* (2^K_j: interval coefficients hit by a nonzero solution entry,
# plus an interval rhs) — evaluating F_{Z_j} for large K_j is a hypercube-slice
# volume, #P-hard in general. The honest cap is therefore on max_j K_j, not on
# the variable count: a 100-variable row with one uncertain term is trivial.
CLOSED_FORM_MAX_TERMS = _env_int("HARDNESS_CLOSED_FORM_MAX_TERMS", 20)
# The aggregated F_S cross-validation mode additionally enumerates subsets of
# active constraints (2^m); the math layer guards at 12, mirror it here.
AGGREGATED_FS_MAX_CONSTRAINTS = 12
# Multiplicative guard for the sampling engine: scenarios x vars x constraints
# x solutions.
CELL_BUDGET = _env_int("HARDNESS_CELL_BUDGET", 200_000_000)


class Engine(str, Enum):
    closed_form = "closed_form"
    sampling = "sampling"


class Mode(str, Enum):
    weighted = "weighted"
    aggregated = "aggregated"
    aggregated_fs = "aggregated_fs"


class HardnessOptions(BaseModel):
    """Engine selection and tuning knobs."""

    engine: Engine = Field(
        default=Engine.closed_form,
        description="`closed_form` (exact Irwin-Hall CDF; best for small "
        "problems) or `sampling` (Monte-Carlo; scales to large problems and "
        "supports bootstrap confidence intervals).",
    )
    mode: Mode = Field(
        default=Mode.weighted,
        description="Closed-form only. `weighted` sums per-constraint hardness "
        "with the given weights; `aggregated` uses S = sum of positive-part "
        "violations (weight-free; computed exactly in O(m) via per-constraint "
        "truncated means); `aggregated_fs` recomputes the same value through "
        "the explicit aggregate CDF F_S (exponential in constraints; "
        "cross-validation only).",
    )
    binary: bool = Field(
        default=False,
        description="If true, the integer_variables must be 0/1 (not just "
        "integer).",
    )
    number_of_scenarios: int = Field(
        default=2000,
        ge=1,
        le=MAX_SCENARIOS,
        description="Sampling engine: how many coefficient scenarios to draw.",
    )
    bootstrap: bool = Field(
        default=False,
        description="Sampling engine: also return a bootstrap confidence "
        "interval per solution.",
    )
    n_boot: int = Field(
        default=1000,
        ge=1,
        le=100_000,
        description="Sampling engine: number of bootstrap resamples (if "
        "bootstrap is true).",
    )
    ci: float = Field(
        default=0.95,
        gt=0.0,
        lt=1.0,
        description="Sampling engine: bootstrap confidence level.",
    )
    random_state: Optional[int] = Field(
        default=None,
        description="Sampling engine: RNG seed for reproducibility.",
    )
    include_log: bool = Field(
        default=False,
        description="If true, the run's timing log is returned with the result.",
    )


class CandidateSolution(BaseModel):
    """One decision vector to score, with an optional label."""

    x: List[float] = Field(
        ..., min_length=1, description="Decision vector (one entry per variable)."
    )
    label: Optional[str] = Field(
        default=None, description="Optional human-readable label for this solution."
    )


class HardnessRequest(BaseModel):
    """An optimization problem with interval coefficients plus solutions to score.

    Constraints are ``A.x <= b`` where each coefficient is drawn uniformly from
    ``[lb_A, ub_A]`` and each right-hand side from ``[lb_b, ub_b]``. Hardness
    depends only on the constraints and the solution, so the objective is
    optional and ignored (accepted for interoperability with sirom payloads).
    """

    lb_A: List[List[float]] = Field(
        ..., min_length=1, description="Lower bound of the constraint matrix "
        "(rows = constraints, columns = variables)."
    )
    ub_A: List[List[float]] = Field(
        ..., min_length=1, description="Upper bound of the constraint matrix "
        "(same shape as lb_A)."
    )
    lb_b: List[float] = Field(
        ..., min_length=1, description="Lower bound of the right-hand-side vector."
    )
    ub_b: List[float] = Field(
        ..., min_length=1, description="Upper bound of the right-hand-side vector."
    )
    integer_variables: List[int] = Field(
        default_factory=list,
        description="Indices of variables required to be integer; only these "
        "components of each solution are integrality-checked.",
    )
    weights: Optional[List[float]] = Field(
        default=None,
        description="Per-constraint importance weights for the weighted engine "
        "(one per constraint; normalized internally). Default: uniform.",
    )
    objective: Optional[List[float]] = Field(
        default=None,
        description="Ignored by hardness; accepted so a sirom SolveRequest "
        "problem can be scored directly.",
    )
    solutions: List[CandidateSolution] = Field(
        ..., min_length=1, description="The set of candidate solutions to score."
    )
    options: HardnessOptions = Field(default_factory=HardnessOptions)

    model_config = {"json_schema_extra": {"examples": [EXAMPLE_REQUEST]}}

    @model_validator(mode="after")
    def _check_shapes_and_bounds(self) -> "HardnessRequest":
        n_constraints = len(self.lb_A)
        if n_constraints > MAX_CONSTRAINTS:
            raise ValueError(
                f"Too many constraints: {n_constraints} > {MAX_CONSTRAINTS} "
                "(HARDNESS_MAX_CONSTRAINTS)."
            )
        n_vars = len(self.lb_A[0])
        if n_vars > MAX_VARS:
            raise ValueError(
                f"Too many variables: {n_vars} > {MAX_VARS} (HARDNESS_MAX_VARS)."
            )
        if len(self.solutions) > MAX_SOLUTIONS:
            raise ValueError(
                f"Too many solutions: {len(self.solutions)} > {MAX_SOLUTIONS} "
                "(HARDNESS_MAX_SOLUTIONS)."
            )

        # Cross-field shape consistency.
        if len(self.ub_A) != n_constraints:
            raise ValueError("lb_A and ub_A must have the same number of rows.")
        if not (len(self.lb_b) == len(self.ub_b) == n_constraints):
            raise ValueError(
                "lb_b and ub_b must have one entry per constraint row "
                f"(expected {n_constraints})."
            )
        for label, matrix in (("lb_A", self.lb_A), ("ub_A", self.ub_A)):
            for i, row in enumerate(matrix):
                if len(row) != n_vars:
                    raise ValueError(
                        f"{label} row {i} has {len(row)} entries; expected "
                        f"{n_vars} (one per variable)."
                    )

        # Interval orientation: lower bound must not exceed upper bound.
        for i, (lo_row, hi_row) in enumerate(zip(self.lb_A, self.ub_A)):
            for j, (lo, hi) in enumerate(zip(lo_row, hi_row)):
                if lo > hi:
                    raise ValueError(
                        f"lb_A[{i}][{j}] ({lo}) exceeds ub_A[{i}][{j}] ({hi}); "
                        "lower bounds must not exceed upper bounds."
                    )
        for i, (lo, hi) in enumerate(zip(self.lb_b, self.ub_b)):
            if lo > hi:
                raise ValueError(
                    f"lb_b[{i}] ({lo}) exceeds ub_b[{i}] ({hi}); lower bounds "
                    "must not exceed upper bounds."
                )

        # Weights, if provided, are one per constraint and strictly positive
        # (paper Definition: p_j > 0 — every constraint contributes to the score).
        if self.weights is not None:
            if len(self.weights) != n_constraints:
                raise ValueError(
                    f"weights has {len(self.weights)} entries; expected one per "
                    f"constraint ({n_constraints})."
                )
            if any(w <= 0 for w in self.weights):
                raise ValueError(
                    "weights must be strictly positive (p_j > 0); to drop a "
                    "constraint, omit it from the problem instead."
                )

        # Integer-variable indices must reference real variables.
        for idx in self.integer_variables:
            if not (0 <= idx < n_vars):
                raise ValueError(
                    f"integer_variables index {idx} is out of range [0, {n_vars})."
                )

        # Every solution must have one entry per variable.
        for s, sol in enumerate(self.solutions):
            if len(sol.x) != n_vars:
                raise ValueError(
                    f"solutions[{s}].x has {len(sol.x)} entries; expected "
                    f"{n_vars} (one per variable)."
                )

        # Engine-specific work guards.
        if self.options.engine == Engine.closed_form:
            # K_j = uncertain coefficients in row j that some candidate solution
            # actually activates (x_i != 0), plus an interval rhs. The exact
            # evaluation costs 2^K_j per constraint, so the cap is on max_j K_j.
            active_col = [
                any(sol.x[i] != 0.0 for sol in self.solutions)
                for i in range(n_vars)
            ]
            k_max = 0
            for j in range(n_constraints):
                k = sum(
                    1
                    for i in range(n_vars)
                    if active_col[i] and self.lb_A[j][i] != self.ub_A[j][i]
                )
                if self.lb_b[j] != self.ub_b[j]:
                    k += 1
                k_max = max(k_max, k)
            if k_max > CLOSED_FORM_MAX_TERMS:
                raise ValueError(
                    f"The closed_form engine is exponential in the number of "
                    f"uncertain terms per constraint (2^K_j); max K_j = {k_max} "
                    f"> {CLOSED_FORM_MAX_TERMS} (HARDNESS_CLOSED_FORM_MAX_TERMS). "
                    "Use engine='sampling' for constraints with many uncertain "
                    "coefficients."
                )
            if (
                self.options.mode == Mode.aggregated_fs
                and n_constraints > AGGREGATED_FS_MAX_CONSTRAINTS
            ):
                raise ValueError(
                    f"mode='aggregated_fs' enumerates subsets of constraints "
                    f"(2^m); {n_constraints} > {AGGREGATED_FS_MAX_CONSTRAINTS}. "
                    "Use mode='aggregated' (linear in m, identical value)."
                )
        else:
            cells = (
                self.options.number_of_scenarios
                * max(n_vars, 1)
                * n_constraints
                * len(self.solutions)
            )
            if cells > CELL_BUDGET:
                raise ValueError(
                    f"Problem too large: scenarios x variables x constraints x "
                    f"solutions = {cells} exceeds the budget of {CELL_BUDGET} "
                    "(HARDNESS_CELL_BUDGET). Reduce scenarios or problem size."
                )
        return self


class HardnessResult(BaseModel):
    """Hardness of one candidate solution."""

    label: str
    eta: float = Field(..., description="Hardness in [0, 1]; higher is more robust.")
    betas: Optional[List[float]] = Field(
        default=None, description="Per-constraint worst-case violation (brittleness)."
    )
    etas_per_constraint: Optional[List[float]] = Field(
        default=None,
        description="Closed-form (weighted and aggregated): per-constraint "
        "hardness eta_j = 1 - E[Z_j+]/beta_j.",
    )
    expected_violation_per_constraint: Optional[List[float]] = Field(
        default=None,
        description="Closed-form: exact truncated mean E[Z_j+] per constraint "
        "(the mean-violation identity gives eta_j = 1 - E[Z_j+]/beta_j).",
    )
    p_violation_per_constraint: Optional[List[float]] = Field(
        default=None,
        description="Closed-form: exact violation probability "
        "P(Z_j > 0) = 1 - F_j(0) per constraint. Report alongside eta: hardness "
        "is a magnitude statement, not a protection probability.",
    )
    p_violation_any: Optional[float] = Field(
        default=None,
        description="Closed-form: P(at least one constraint violated) = "
        "1 - prod_j pi_j, valid under row-wise independence of the coefficient "
        "intervals (paper Assumption 1).",
    )
    beta_sum: Optional[float] = Field(
        default=None, description="Closed-form aggregated: sum of brittleness."
    )
    pis: Optional[List[float]] = Field(
        default=None,
        description="Closed-form: per-constraint P(no violation) = F_j(0).",
    )
    beta_S_plus: Optional[float] = Field(
        default=None, description="Sampling: aggregated brittleness estimate."
    )
    ci_lower: Optional[float] = Field(
        default=None, description="Sampling + bootstrap: lower confidence bound."
    )
    ci_upper: Optional[float] = Field(
        default=None, description="Sampling + bootstrap: upper confidence bound."
    )


class HardnessSummary(BaseModel):
    """At-a-glance run statistics."""

    engine: str
    mode: Optional[str] = None
    n_variables: int
    n_constraints: int
    n_solutions: int
    hardest_label: str = Field(..., description="Label of the most robust solution.")
    hardest_eta: float
    runtime_seconds: float


class HardnessResponse(BaseModel):
    """The result of a hardness job: a ranking of the candidate solutions."""

    results: List[HardnessResult] = Field(
        ..., description="Per-solution hardness, sorted by eta descending."
    )
    summary: HardnessSummary
    warnings: List[str] = Field(default_factory=list)
    log: Optional[List[str]] = Field(
        default=None, description="Internal run log (only if include_log was set)."
    )


class JobStatus(str, Enum):
    pending = "pending"
    running = "running"
    succeeded = "succeeded"
    failed = "failed"


class JobCreatedResponse(BaseModel):
    """Returned by ``POST /hardness`` (HTTP 202)."""

    job_id: str
    status: JobStatus
    result_url: str = Field(..., description="Poll this URL for the result.")


class JobStatusResponse(BaseModel):
    """Returned by ``GET /jobs/{job_id}``."""

    job_id: str
    status: JobStatus
    result: Optional[HardnessResponse] = Field(
        default=None, description="Present once status is `succeeded`."
    )
    errors: Optional[List[str]] = Field(
        default=None, description="Present once status is `failed`."
    )
