"""RRF — Radius of Robust Feasibility, per-solution feasibility-margin analogue (E4-S03).

The radius of robust feasibility (Ben-Tal/Nemirovski lineage; here a per-solution analogue)
is the largest scaling of the uncertainty that a fixed solution can absorb while remaining
(strongly) feasible. For the centered interval box, scale every half-width by s >= 0; the
worst-case violation of constraint j is then

    beta_hat_j(s) = mu_j + s * H_j,   mu_j = g^c_j - b^c_j,   H_j = g^w_j + b^w_j,

where (g^c, g^w) is the LHS interval center/halfwidth and (b^c, b^w) the RHS's. The solution
is strongly feasible iff max_j beta_hat_j(s) <= 0, so the radius is

    RRF(x) = min_j ( -mu_j / H_j )   if every mu_j < 0  (nominal strictly feasible),
           = 0                        if any mu_j >= 0  (nominal already violates).

Higher RRF = more uncertainty absorbed = more robust. RRF >= 1 means the solution is strongly
feasible for the actual box (s = 1); RRF < 1 means it is only weakly feasible; RRF = 0 means the
nominal (midpoint) point is already infeasible. This is the worst-case radial robustness, a
natural foil to hardness's distribution-integrated score.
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
    mu = 0.5 * (L + U) - 0.5 * (problem.lb_b + problem.ub_b)   # nominal (midpoint) violation
    H = 0.5 * (U - L) + 0.5 * (problem.ub_b - problem.lb_b)    # half-width sum (>= 0)

    if np.any(mu >= 0.0):
        radius = 0.0                       # nominal point already violates a constraint
    else:
        # every mu_j < 0; radius limited by the first constraint to reach beta_hat = 0
        ratios = np.divide(-mu, H, out=np.full_like(mu, np.inf, dtype=float), where=H > 0.0)
        radius = float(np.min(ratios))
    return {
        "value": radius,                   # higher = more robust
        "radius": radius,
        "strongly_feasible_nominal_box": bool(radius >= 1.0),
    }


SCORER = register(Scorer(
    name="rrf",
    higher_is_better=True,
    fn=rrf,
    description="Radius of robust feasibility (largest absorbable uncertainty scale); higher is more robust.",
))
