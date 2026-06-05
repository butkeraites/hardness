"""Brittleness scorer β(x) — the aggregated worst-case constraint violation (E4-S01).

For each constraint, β̂_j = sup over the interval box of the violation g_j = (A·x - b)_j,
and the non-negative brittleness β_j = max(β̂_j, 0) (a constraint that cannot be violated
even in the worst case contributes nothing). The scalar score is the aggregate Σ_j β_j —
the total worst-case violation — for which *lower is more robust*.

This is the same β the paper defines (§Block C, proofs/00-model.md) and that
``hardness_fechado`` computes internally as ``info["beta"]``; here it is exposed as a
standalone baseline behind the unified ``Scorer`` interface.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register


def brittleness(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    inf_g, sup_g = problem.violation_bounds(x)
    beta_signed = sup_g                       # β̂_j, may be negative
    beta = np.maximum(beta_signed, 0.0)       # β_j >= 0
    return {
        "value": float(beta.sum()),           # aggregate worst-case violation (lower = robust)
        "beta_aggregate": float(beta.sum()),
        "beta_max": float(beta.max()) if beta.size else 0.0,
        "beta_per_constraint": beta.tolist(),
        "beta_signed": beta_signed.tolist(),
    }


SCORER = register(Scorer(
    name="brittleness",
    higher_is_better=False,
    fn=brittleness,
    description="Aggregated worst-case violation Σ_j max(0, sup_v g_j); lower is more robust.",
))
