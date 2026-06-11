"""The two hardness engines wrapped as scorers (E4-S05: "both hardness_* engines
implement the unified interface").

So the E6 harness can rank by hardness alongside the baselines without special-casing.
Both expose the exact closed form; higher hardness = more robust. The sampling engine is
not registered here (it needs a scenario budget / RNG seed and is better driven directly
by the E5 sampler), but the closed-form weighted and aggregated modes cover the comparison.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from hardness_fechado import LPIntervalConstraint, OPUUHardness

from . import Problem, Scorer, register


def _constraints(problem: Problem):
    return [
        LPIntervalConstraint(problem.lb_A[j], problem.ub_A[j],
                             float(problem.lb_b[j]), float(problem.ub_b[j]))
        for j in range(problem.m)
    ]


def _hardness(problem: Problem, x: np.ndarray, mode: str) -> Dict[str, Any]:
    calc = OPUUHardness(_constraints(problem))  # weights default to uniform 1/m
    res = calc.hardness(x, mode=mode)
    out: Dict[str, Any] = {"value": float(res["eta"]), "eta": float(res["eta"]), "mode": mode}
    if "betas" in res:
        out["betas"] = [float(v) for v in res["betas"]]
    # Per-constraint diagnostics (Major 8: report eta jointly with P(violation)).
    for key in (
        "etas_per_constraint",
        "expected_violation_per_constraint",
        "p_violation_per_constraint",
    ):
        if key in res:
            out[key] = [float(v) for v in res[key]]
    return out


def hardness_weighted(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    return _hardness(problem, x, "weighted")


def hardness_aggregated(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    return _hardness(problem, x, "aggregated")


SCORER_WEIGHTED = register(Scorer(
    name="hardness_weighted",
    higher_is_better=True,
    fn=hardness_weighted,
    description="Closed-form weighted hardness η = Σ p_j η_j (uniform weights); higher is better.",
))

SCORER_AGGREGATED = register(Scorer(
    name="hardness_aggregated",
    higher_is_better=True,
    fn=hardness_aggregated,
    description="Closed-form aggregated hardness η = (1/B)∫_0^B F_S; higher is better.",
))
