"""bw-robustness scorer (E4-S04), after Roy (2010) / Gabrel, Murat & Wu (2013).

The bw-robustness criterion (Gabrel et al. 2013, §4.1) uses two decision-maker levels b ≤ w:
``w`` is a value the cost must NOT exceed in ANY scenario (a guaranteed floor), and ``b`` is the
value the DM wants to achieve in as many scenarios as possible (the target). The bw-robustness of
a solution is

    v_bw(x) = 0                               if max_s cost_s > w   (floor violated somewhere),
            = #{ s : cost_s <= b }            otherwise.

Here "cost" is the aggregate violation S = sum_j (a_j·x - b_j)^+ (lower is better). We report it as
a fraction of scenarios and sweep (b, w) as multiples of the solution's worst-case brittleness
B = sum_j beta_j (the natural per-solution violation scale, since S <= B always). The headline
scalar uses the strict target b = 0 with floor w = 0.8·B, so it rewards solutions that are feasible
in many scenarios AND whose worst case stays well below the theoretical worst — a scenario-counting,
floor-gated criterion distinct from both hardness (distribution integral) and chance-ε (one quantile).
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register
from ._sampling import aggregate_violations

W_FRAC = 0.8          # floor: tolerate a worst case up to 0.8 * B
B_FRACS = (0.0, 0.1, 0.25)
W_FRACS = (0.5, 0.8, 1.0)


def bw(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    _, sup_g = problem.violation_bounds(x)
    B = float(np.maximum(sup_g, 0.0).sum())     # worst-case aggregate brittleness; S <= B always
    S = aggregate_violations(problem, x)
    worst = float(S.max())

    def v_bw(b_level: float, w_level: float) -> float:
        if worst > w_level:
            return 0.0                           # floor violated in some scenario
        return float(np.mean(S <= b_level))      # fraction of scenarios meeting target b

    sweep = {f"b={bf}|w={wf}": v_bw(bf * B, wf * B) for bf in B_FRACS for wf in W_FRACS}
    headline = v_bw(0.0, W_FRAC * B) if B > 0.0 else 1.0   # strict target, 0.8B floor
    return {
        "value": headline,                       # bw-robustness fraction; higher = more robust
        "worst_violation": worst,
        "brittleness_B": B,
        "sweep_b_w": sweep,
    }


SCORER = register(Scorer(
    name="bw",
    higher_is_better=True,
    fn=bw,
    description="bw-robustness: fraction of scenarios feasible (target b=0) if worst case <= 0.8*B (Roy 2010); higher is more robust.",
))
