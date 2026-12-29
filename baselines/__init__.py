"""Baseline robustness scorers for interval-LP solutions (backlog Epic E4).

Every competitor measure the paper positions against — brittleness (E4-S01),
weak/strong feasibility (E4-S05), and later NVDIC / RRF / chance-ε / bw (E4-S02..S04)
— is implemented here behind ONE interface so the E6 experiment harness can call
them uniformly alongside the two ``hardness_*`` engines:

    from baselines import Problem, score
    prob = Problem.from_schema(request)        # the sirom / hardness_service schema
    results = score(prob, x)                    # {scorer_name: {"value": ..., ...}}

A scorer is a :class:`Scorer` (a name, a higher/lower-is-better direction, and a
``score(problem, x) -> dict`` function whose dict always carries a scalar ``"value"``
used for ranking). New baselines register themselves; ``score`` runs all of them.

The problem schema is the same ``lb_A, ub_A, lb_b, ub_b, integer_variables`` shape
sirom produces and ``hardness_service`` scores, in canonical ``A·x <= b`` form, so a
sirom payload can be scored without translation.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

from .tolerance import SOLVER_TOL

__all__ = ["Problem", "Scorer", "register", "REGISTRY", "score"]


@dataclass
class Problem:
    """An interval-LP: ``A·x <= b`` with ``A in [lb_A, ub_A]``, ``b in [lb_b, ub_b]``.

    ``lb_A``/``ub_A`` are ``(m, n)`` (rows = constraints, cols = variables); ``lb_b``/
    ``ub_b`` are ``(m,)``. ``integer_variables`` lists the integrality-constrained
    variable indices (unused by the geometric scorers; kept for interoperability).
    """

    lb_A: np.ndarray
    ub_A: np.ndarray
    lb_b: np.ndarray
    ub_b: np.ndarray
    integer_variables: Tuple[int, ...] = ()
    tol: float = SOLVER_TOL      # see baselines/tolerance.py; 0 = raw floats

    def __post_init__(self) -> None:
        self.lb_A = np.asarray(self.lb_A, dtype=float)
        self.ub_A = np.asarray(self.ub_A, dtype=float)
        self.lb_b = np.asarray(self.lb_b, dtype=float).reshape(-1)
        self.ub_b = np.asarray(self.ub_b, dtype=float).reshape(-1)
        self.integer_variables = tuple(int(i) for i in self.integer_variables)
        if self.lb_A.shape != self.ub_A.shape:
            raise ValueError("lb_A and ub_A must have the same shape.")
        if self.lb_A.ndim != 2:
            raise ValueError("lb_A/ub_A must be 2-D (constraints x variables).")
        if not (self.lb_b.shape[0] == self.ub_b.shape[0] == self.lb_A.shape[0]):
            raise ValueError("lb_b/ub_b length must equal the number of constraints.")
        if np.any(self.lb_A > self.ub_A) or np.any(self.lb_b > self.ub_b):
            raise ValueError("Every lower bound must be <= its upper bound.")

    @property
    def m(self) -> int:
        """Number of constraints."""
        return int(self.lb_A.shape[0])

    @property
    def n(self) -> int:
        """Number of variables."""
        return int(self.lb_A.shape[1])

    @classmethod
    def from_schema(cls, d: Dict[str, Any]) -> "Problem":
        """Build from the shared ``lb_A, ub_A, lb_b, ub_b[, integer_variables]`` dict
        (a sirom problem or a ``hardness_service`` request body)."""
        return cls(
            lb_A=d["lb_A"],
            ub_A=d["ub_A"],
            lb_b=d["lb_b"],
            ub_b=d["ub_b"],
            integer_variables=tuple(d.get("integer_variables", ()) or ()),
        )

    def row_tol(self, x: Sequence[float]) -> np.ndarray:
        """Per-row threshold below which an excess is solver residue, shape ``(m,)``."""
        x = np.abs(np.asarray(x, dtype=float).reshape(-1))
        activity = np.maximum(np.abs(self.lb_A), np.abs(self.ub_A)) @ x
        rhs = np.maximum(np.abs(self.lb_b), np.abs(self.ub_b))
        return self.tol * np.maximum(1.0, np.maximum(activity, rhs))

    def snap(self, g: np.ndarray, x: Sequence[float]) -> np.ndarray:
        """Set violations ``g`` (last axis = rows) within ``row_tol(x)`` of zero to 0."""
        g = np.asarray(g, dtype=float)
        return np.where(np.abs(g) <= self.row_tol(x), 0.0, g)

    def nominal_violation(self, x: Sequence[float]) -> np.ndarray:
        """Midpoint violation ``mu_j`` (= E[Z_j] under the reference measure), snapped."""
        x = np.asarray(x, dtype=float).reshape(-1)
        mid = 0.5 * (self.lb_A + self.ub_A) @ x - 0.5 * (self.lb_b + self.ub_b)
        return self.snap(mid, x)

    def violation_bounds(self, x: Sequence[float]) -> Tuple[np.ndarray, np.ndarray]:
        """Per-constraint worst- and best-case violation of ``g_j = (A·x - b)_j`` over
        the interval box, returned as ``(inf_g, sup_g)`` each of shape ``(m,)``.

        For each term ``A_ji x_i`` the extremes over ``[lb_A_ji, ub_A_ji]`` are
        ``min/max(lb_A_ji x_i, ub_A_ji x_i)`` (handles ``x_i`` of either sign); ``-b_j``
        is extremised at ``-lb_b_j`` (sup) and ``-ub_b_j`` (inf). This matches
        ``LPIntervalConstraint.build_distribution`` in ``hardness_fechado``. Values
        within the solver tolerance of zero are exactly zero (``snap``).
        """
        x = np.asarray(x, dtype=float).reshape(-1)
        if x.shape[0] != self.n:
            raise ValueError(f"solution has {x.shape[0]} entries, expected {self.n}.")
        lo_term = np.minimum(self.lb_A * x, self.ub_A * x)  # (m, n)
        hi_term = np.maximum(self.lb_A * x, self.ub_A * x)
        sup_g = hi_term.sum(axis=1) - self.lb_b
        inf_g = lo_term.sum(axis=1) - self.ub_b
        return self.snap(inf_g, x), self.snap(sup_g, x)


@dataclass(frozen=True)
class Scorer:
    """A named robustness measure with a ranking direction.

    ``fn(problem, x)`` must return a dict containing a scalar ``"value"`` (the
    quantity solutions are ranked by); ``higher_is_better`` says which way.
    """

    name: str
    higher_is_better: bool
    fn: Callable[[Problem, np.ndarray], Dict[str, Any]]
    description: str = ""

    def score(self, problem: Problem, x: Sequence[float]) -> Dict[str, Any]:
        result = self.fn(problem, np.asarray(x, dtype=float).reshape(-1))
        if "value" not in result:
            raise ValueError(f"scorer '{self.name}' returned no 'value' key.")
        result.setdefault("scorer", self.name)
        result.setdefault("higher_is_better", self.higher_is_better)
        return result


REGISTRY: Dict[str, Scorer] = {}


def register(scorer: Scorer) -> Scorer:
    """Register a scorer under its name (idempotent overwrite); returns it."""
    REGISTRY[scorer.name] = scorer
    return scorer


def score(
    problem: Problem,
    x: Sequence[float],
    names: Optional[Sequence[str]] = None,
) -> Dict[str, Dict[str, Any]]:
    """Run the registered scorers on ``(problem, x)`` and return
    ``{scorer_name: result_dict}``. ``names`` selects a subset (default: all)."""
    chosen = list(REGISTRY) if names is None else list(names)
    out: Dict[str, Dict[str, Any]] = {}
    for nm in chosen:
        if nm not in REGISTRY:
            raise KeyError(f"no scorer named '{nm}'; registered: {sorted(REGISTRY)}")
        out[nm] = REGISTRY[nm].score(problem, x)
    return out


# Populate the registry. Imported last so the names above are already defined.
from . import brittleness as brittleness  # noqa: E402,F401
from . import feasibility as feasibility  # noqa: E402,F401
from . import hardness as hardness  # noqa: E402,F401
from . import nvdic as nvdic  # noqa: E402,F401
from . import rrf as rrf  # noqa: E402,F401
from . import chance as chance  # noqa: E402,F401
from . import bw as bw  # noqa: E402,F401
from . import gamma_protection as gamma_protection  # noqa: E402,F401
