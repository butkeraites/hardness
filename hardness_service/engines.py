"""Compute glue between the HTTP schema and the hardness math.

Two engines, both numpy-in / JSON-safe-out (numpy arrays are converted to lists
and the heavy ``details`` cache is dropped):

* ``closed_form`` — exact Irwin-Hall CDF via ``OPUUHardness`` (weighted or
  aggregated). Best for small problems.
* ``sampling`` — Monte-Carlo: draw coefficient scenarios from the intervals,
  form the violation tensor, and reuse ``compute_hardness_batch`` (with optional
  bootstrap CIs). Scales to large problems; its eta matches the aggregated
  definition.

Each returns a list of plain dicts aligned with ``schemas.HardnessResult``.
"""

from __future__ import annotations

from typing import Any, Dict, List, Sequence, Tuple

import numpy as np

from hardness_com_sampling import compute_hardness_batch
from hardness_fechado import (
    LPIntervalConstraint,
    OPUUHardness,
    assert_integer_solution,
)

# A candidate is (label, x-vector).
Candidate = Tuple[str, Sequence[float]]


def _validate_integers(x: np.ndarray, integer_variables: Sequence[int], binary: bool) -> None:
    """Validate only the integer-constrained components (supports mixed-integer)."""
    if len(integer_variables) == 0:
        return
    idx = list(integer_variables)
    # Reuse the math layer's validator on the integer subset; it raises
    # ValueError with a clear message on non-integer / non-binary values.
    assert_integer_solution(x[idx], binary=binary)


def closed_form(
    lb_A: List[List[float]],
    ub_A: List[List[float]],
    lb_b: List[float],
    ub_b: List[float],
    integer_variables: Sequence[int],
    weights: Sequence[float] | None,
    candidates: List[Candidate],
    mode: str,
    binary: bool,
) -> List[Dict[str, Any]]:
    a_lo = np.asarray(lb_A, dtype=float)
    a_hi = np.asarray(ub_A, dtype=float)
    constraints = [
        LPIntervalConstraint(a_lo[j], a_hi[j], float(lb_b[j]), float(ub_b[j]))
        for j in range(a_lo.shape[0])
    ]
    w = np.asarray(weights, dtype=float) if weights is not None else None
    calc = OPUUHardness(constraints, weights=w)

    results: List[Dict[str, Any]] = []
    for label, x_list in candidates:
        x = np.asarray(x_list, dtype=float)
        _validate_integers(x, integer_variables, binary)
        res = calc.hardness(x, mode=mode)
        row: Dict[str, Any] = {
            "label": label,
            "eta": float(res["eta"]),
            "betas": np.asarray(res["betas"]).tolist(),
        }
        # Per-constraint diagnostics (weighted + aggregated linear path): exact
        # truncated mean E[Z_j+] and violation probability P(Z_j > 0) = 1 - F_j(0).
        for key in (
            "etas_per_constraint",
            "expected_violation_per_constraint",
            "p_violation_per_constraint",
        ):
            if key in res:
                row[key] = np.asarray(res[key]).tolist()
        if "beta_sum" in res:
            row["beta_sum"] = float(res["beta_sum"])
        if "pis" in res:
            pis = np.asarray(res["pis"], dtype=float)
            row["pis"] = pis.tolist()
            # P(any violation) under *row-wise independence* (paper Assumption 1).
            row["p_violation_any"] = float(1.0 - np.prod(pis))
        results.append(row)
    return results


def sampling(
    lb_A: List[List[float]],
    ub_A: List[List[float]],
    lb_b: List[float],
    ub_b: List[float],
    candidates: List[Candidate],
    number_of_scenarios: int,
    bootstrap: bool,
    n_boot: int,
    ci: float,
    random_state: int | None,
) -> List[Dict[str, Any]]:
    a_lo = np.asarray(lb_A, dtype=float)
    a_hi = np.asarray(ub_A, dtype=float)
    b_lo = np.asarray(lb_b, dtype=float)
    b_hi = np.asarray(ub_b, dtype=float)
    m, n = a_lo.shape
    N = number_of_scenarios

    rng = np.random.default_rng(random_state)
    # Draw all scenarios once: A ~ U[lb_A, ub_A] (N,m,n), b ~ U[lb_b, ub_b] (N,m).
    A = a_lo + (a_hi - a_lo) * rng.random((N, m, n))
    b = b_lo + (b_hi - b_lo) * rng.random((N, m))

    labels = [label for label, _ in candidates]
    X = np.asarray([np.asarray(x, dtype=float) for _, x in candidates])  # (S, n)
    # Violations g_j(x, v) = a_j . x - b_j  for every scenario and solution.
    # einsum: (N,m,n) x (S,n) -> (S,N,m)
    violations = np.einsum("nmk,sk->snm", A, X) - b[None, :, :]

    batch = compute_hardness_batch(
        violations,
        bootstrap=bootstrap,
        n_boot=n_boot,
        random_state=random_state,
        ci=ci,
        labels=labels,
    )

    results: List[Dict[str, Any]] = []
    for row in batch:
        out: Dict[str, Any] = {
            "label": str(row["label"]),
            "eta": float(row["hardness"]),
            "beta_S_plus": float(row["beta_S_plus"]),
        }
        if bootstrap:
            out["ci_lower"] = float(row["ci_lower"])
            out["ci_upper"] = float(row["ci_upper"])
        results.append(out)
    return results
