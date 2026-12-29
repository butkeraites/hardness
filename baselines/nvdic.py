"""NVDIC — Normalized Violation Degree of Interval Constraint (E4-S02).

Reimplements the center/halfwidth violation degree of Cheng, Liu, Tang & Tan,
"Direct optimization of uncertain structures based on degree of interval constraint
violation", Computers & Structures 182 (2017) 41-54 — the paper's "closest threat"
to hardness (it also turns interval-constraint violation into a sortable score, but
from a center+halfwidth summary, not the violation *distribution*).

For each constraint the interval LP gives a ≤-constraint ``g_j(x) <= b_j`` whose LHS
``a_j·x`` is interval-valued ``<g^c, g^w>`` (center, halfwidth) and whose RHS ``b_j`` is
interval-valued ``<b^c, b^w>``. The NVDIC is the pair ``<NVD^c, NVD^w>`` (Cheng eq. 4,
the ≤ branch / its cases (1)-(3) on p. 44):

    NVD^c = max( (g^c - b^c) / (|g^c| + |b^c|), 0 )
    NVD^w = |g^w - b^w| / (g^w + b^w)            if g^c >  b^c
          = (g^w - b^w) / (g^w + b^w)            if g^c == b^c and g^w > b^w
          = 0                                    otherwise

and the Total NVDIC is the component-wise sum over constraints (Cheng eq. 5). Cheng's
preferential guidelines (§3.3) sort by the center total first, then the halfwidth total;
a vector is feasible iff Total NVDIC = <0,0>. We therefore expose the center total as the
scalar ``value`` (lower = more robust) with the halfwidth total as the secondary key.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register


def _safe_div(num: np.ndarray, den: np.ndarray) -> np.ndarray:
    """Element-wise num/den, returning 0 where den == 0 (degenerate interval)."""
    return np.divide(num, den, out=np.zeros_like(num, dtype=float), where=den != 0.0)


def nvdic(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    x = np.asarray(x, dtype=float).reshape(-1)
    lo_term = np.minimum(problem.lb_A * x, problem.ub_A * x)   # (m, n)
    hi_term = np.maximum(problem.lb_A * x, problem.ub_A * x)
    L = lo_term.sum(axis=1)                                    # LHS lower bound per constraint
    U = hi_term.sum(axis=1)                                    # LHS upper bound
    gc = 0.5 * (L + U)          # LHS center g^c
    gw = 0.5 * (U - L)          # LHS halfwidth g^w (>= 0)
    bc = 0.5 * (problem.lb_b + problem.ub_b)   # RHS center b^c
    bw = 0.5 * (problem.ub_b - problem.lb_b)   # RHS halfwidth b^w (>= 0)

    # Excesso nominal com a tolerancia do solver: um plano nominalmente viavel tem
    # centro 0 por definicao; sem isto o residuo (~1e-9) do solver vira "nota".
    excess = problem.nominal_violation(x)
    nvd_c = np.maximum(_safe_div(excess, np.abs(gc) + np.abs(bc)), 0.0)
    width = _safe_div(np.abs(gw - bw), gw + bw)
    nvd_w = np.where(excess > 0.0, width,
                     np.where((excess == 0.0) & (gw > bw), _safe_div(gw - bw, gw + bw), 0.0))

    total_c = float(nvd_c.sum())
    total_w = float(nvd_w.sum())
    return {
        "value": total_c,                  # Total NVDIC center; lower = more robust (primary key)
        "total_nvdic_center": total_c,
        "total_nvdic_width": total_w,      # secondary preferential-guideline key
        "nvdic_center_per_constraint": nvd_c.tolist(),
        "feasible_nvdic": bool(total_c == 0.0 and total_w == 0.0),
        # Raw Cheng-eq.-4 inputs, so a paper table can SHOW the NVDIC=0 computation
        # for weakly feasible solutions (referee Minor 8) instead of asserting it.
        "components_per_constraint": {
            "g_center": gc.tolist(), "g_halfwidth": gw.tolist(),
            "b_center": bc.tolist(), "b_halfwidth": bw.tolist(),
        },
    }


SCORER = register(Scorer(
    name="nvdic",
    higher_is_better=False,
    fn=nvdic,
    description="Total NVDIC center (Cheng et al. 2017 eq. 4-5); lower is more robust.",
))
