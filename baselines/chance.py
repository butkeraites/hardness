"""Chance-constraint feasibility scorer (E4-S04), single-quantile.

A chance constraint accepts a solution if it stays feasible with probability >= 1-ε.
For the aggregate violation S = sum_j (a_j·x - b_j)^+ over the interval uncertainty, the
single-quantile criterion at level ε is the (1-ε)-quantile of S: the violation level the
solution stays under except with probability ε. The solution is chance-ε-feasible iff that
quantile is <= 0. Reported at ε ∈ {0.01, 0.05, 0.10}; the headline scalar is the ε = 0.05
quantile (lower = more robust).

Distinct from hardness by construction: η integrates the *whole* violation CDF, while the
chance criterion reads a *single* tail quantile — so the two rank solutions differently.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register
from ._sampling import aggregate_violations

EPSILONS = (0.01, 0.05, 0.10)


def chance(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    S = aggregate_violations(problem, x)
    quantiles = {eps: float(np.quantile(S, 1.0 - eps)) for eps in EPSILONS}
    feasible = {eps: bool(quantiles[eps] <= 0.0) for eps in EPSILONS}
    return {
        "value": quantiles[0.05],                      # (1-ε)-quantile of S at ε=0.05; lower = robust
        "quantiles": {str(eps): quantiles[eps] for eps in EPSILONS},
        "chance_feasible": {str(eps): feasible[eps] for eps in EPSILONS},
        "violation_prob": float(np.mean(S > 0.0)),
    }


SCORER = register(Scorer(
    name="chance",
    higher_is_better=False,
    fn=chance,
    description="Chance-constraint (1-ε)-quantile of the aggregate violation (ε=0.05); lower is more robust.",
))
