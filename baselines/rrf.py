"""RRF — Radius of Robust Feasibility, per-solution feasibility-margin analogue (E4-S03).

The radius of robust feasibility (Ben-Tal/Nemirovski lineage; here a per-solution analogue)
is the largest scaling of the uncertainty that a fixed solution can absorb while remaining
(strongly) feasible. For the centered interval box, scale every half-width by s >= 0; the
worst-case violation of constraint j is then

    beta_hat_j(s) = mu_j + s * H_j,   mu_j = g^c_j - b^c_j,   H_j = g^w_j + b^w_j,

where (g^c, g^w) is the LHS interval center/halfwidth and (b^c, b^w) the RHS's. The solution
is strongly feasible iff max_j beta_hat_j(s) <= 0. Only a row with H_j > 0 can be violated by the
uncertainty at some scale, so only those limit the radius:

    RRF(x) = 0                                     if some mu_j > 0  (nominal already violates),
           = min over {j : H_j > 0} of -mu_j / H_j  otherwise,
           = +inf                                  if no row has H_j > 0.

Correction of 2026-12-28 (experiments/ANALYSIS_PLAN.md, last amendment): the earlier scorer gave 0
to any x with a tight row, even one without uncertainty (the flow equalities of every route).

Higher RRF = more uncertainty absorbed = more robust. RRF >= 1 means the solution is strongly
feasible for the actual box (s = 1). 0 < RRF < 1 means it is nominally feasible but not strongly
feasible, up to the study tolerance: rounding can leave a strongly feasible plan just below 1, so
the label below is read at the tolerance, not from RRF >= 1. RRF = 0 means the nominal (midpoint)
point violates a row, in which case x may even be infeasible for the whole box, or lies on the
edge of a row with uncertainty. This is the worst-case radial robustness, a natural foil to hardness's distribution-integrated score.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register


def rrf(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    x = np.asarray(x, dtype=float).reshape(-1)
    lo_term = np.minimum(problem.lb_A * x, problem.ub_A * x)
    hi_term = np.maximum(problem.lb_A * x, problem.ub_A * x)
    L = lo_term.sum(axis=1)
    U = hi_term.sum(axis=1)
    mu = problem.nominal_violation(x)                          # nominal (midpoint) violation
    H = 0.5 * (U - L) + 0.5 * (problem.ub_b - problem.lb_b)    # half-width sum (>= 0)

    limits = H > problem.row_tol(x)                            # residue in x is not uncertainty
    if np.any(mu > 0.0):
        radius = 0.0                       # nominal point already violates a constraint
    elif limits.any():
        radius = float(np.min(-mu[limits] / H[limits])) + 0.0   # + 0.0: no "-0.0"
    else:
        radius = float("inf")
    return {
        "value": radius,                   # higher = more robust
        "radius": radius,
        # na tolerancia do estudo, como o rotulo de viabilidade; radius >= 1 falharia por arredondamento
        "strongly_feasible_nominal_box": bool(np.all(problem.violation_bounds(x)[1] <= 0.0)),
    }


SCORER = register(Scorer(
    name="rrf",
    higher_is_better=True,
    fn=rrf,
    description="Radius of robust feasibility (largest absorbable uncertainty scale); higher is more robust.",
))
