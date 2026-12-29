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
    res = dict(calc.hardness(x, mode=mode))
    # beta_j residual (na tolerancia do solver) e beta_j = 0: a linha nao viola, eta_j = 1.
    # Sem isto a razao E[Z+]/beta de uma linha justa e 0/0 decidida por ruido.
    residue = (np.asarray(res["betas"]) > 0.0) & (problem.violation_bounds(x)[1] <= 0.0)
    if residue.any():
        for key, neutral in (("betas", 0.0), ("etas_per_constraint", 1.0),
                             ("expected_violation_per_constraint", 0.0),
                             ("p_violation_per_constraint", 0.0)):
            res[key] = np.where(residue, neutral, res[key])
        B = float(res["betas"].sum())
        res["eta"] = (float(np.mean(res["etas_per_constraint"])) if mode == "weighted"
                      else 1.0 if B == 0.0
                      else 1.0 - float(res["expected_violation_per_constraint"].sum()) / B)
    out: Dict[str, Any] = {"value": float(res["eta"]), "eta": float(res["eta"]), "mode": mode}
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
