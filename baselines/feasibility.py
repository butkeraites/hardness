"""Weak/strong feasibility label (E4-S05, after Garajová et al. for interval LP).

For a fixed solution x over the interval box ``A in [lb_A,ub_A]``, ``b in [lb_b,ub_b]``:

- **strong** — feasible for *every* realization: ``sup_v g_j <= 0`` for all j
  (equivalently ``max_j β̂_j <= 0``);
- **weak** — feasible for *some* realization: ``inf_v g_j <= 0`` for all j
  (the rows are independent in the coefficients, so the per-constraint best cases are
  jointly attainable);
- **infeasible** — some constraint is violated even in its best case.

strong ⟹ weak. The scalar ``value`` encodes the class as 2 (strong) / 1 (weak) /
0 (infeasible), higher is better — the categorical analogue η refines into a continuum.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register

_LABEL_VALUE = {"strong": 2, "weak": 1, "infeasible": 0}


def feasibility(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    inf_g, sup_g = problem.violation_bounds(x)
    max_sup = float(sup_g.max()) if sup_g.size else 0.0
    max_inf = float(inf_g.max()) if inf_g.size else 0.0
    if max_sup <= 0.0:
        label = "strong"
    elif max_inf <= 0.0:
        label = "weak"
    else:
        label = "infeasible"
    return {
        "value": _LABEL_VALUE[label],
        "label": label,
        "max_sup_violation": max_sup,   # <= 0 iff strongly feasible
        "max_inf_violation": max_inf,   # <= 0 iff weakly feasible
    }


SCORER = register(Scorer(
    name="feasibility",
    higher_is_better=True,
    fn=feasibility,
    description="Weak/strong/infeasible class for interval LP (2/1/0); higher is better.",
))
