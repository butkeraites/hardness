"""Empirical robustness ground truth (backlog E5-S03).

The *target* every robustness measure (hardness and the E4 baselines) is judged
against in the E6 campaign — NOT a competitor. For a fixed solution under the interval
uncertainty, the Monte-Carlo realized:

- **violation rate** — P(the solution is infeasible under a random scenario) =
  fraction of scenarios in which any constraint is violated;
- **mean violation magnitude** — E[Σ_j (g_j)^+], the expected total positive violation;

each with a bootstrap confidence interval (resampling scenarios). Per-constraint
violation rates are also returned. Seeded and reproducible.

Caveat (from the E4 audit): Monte-Carlo estimates *probabilities*, so it is a valid
oracle for violation rate / magnitude but NOT for the weak/strong feasibility class,
which is an existence property attained at box corners sampling rarely hits.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np
from scipy.stats import bootstrap

from baselines import Problem
from experiments.sampler import sample_scenarios_dist, violation_tensor


def _mean_ci(sample: np.ndarray, ci: float, n_boot: int, seed: int) -> Dict[str, float]:
    """Percentile bootstrap CI for the mean of a 1-D sample (degenerates gracefully
    when the sample is constant, where SciPy would otherwise warn)."""
    point = float(np.mean(sample))
    if np.ptp(sample) == 0.0:
        return {"value": point, "ci_lower": point, "ci_upper": point}
    res = bootstrap(
        (sample,), np.mean, confidence_level=ci, n_resamples=n_boot,
        method="percentile", random_state=np.random.default_rng(seed),
    )
    return {
        "value": point,
        "ci_lower": float(res.confidence_interval.low),
        "ci_upper": float(res.confidence_interval.high),
    }


def ground_truth(
    problem: Problem,
    x: np.ndarray,
    n_scenarios: int = 20_000,
    seed: int = 0,
    n_boot: int = 1_000,
    ci: float = 0.95,
    dist: str = "uniform",
    dist_params: Dict[str, Any] | None = None,
) -> Dict[str, Any]:
    """Monte-Carlo realized robustness of ``x``, with bootstrap CIs. Lower violation
    rate / magnitude == more robust.

    ``dist``/``dist_params`` select the *evaluation* measure (see
    ``sampler.EVAL_DISTS``): the default ``"uniform"`` reproduces the historical
    behavior byte-for-byte; the alternatives implement the misspecification study
    (revision R1, referee Major 3) — the scored measures stay interval-based, only
    this oracle moves."""
    A, b = sample_scenarios_dist(problem, n_scenarios, seed, dist=dist,
                                 **(dist_params or {}))
    g = violation_tensor(problem, x, A, b)                 # (N, m)
    infeasible = (g > 0.0).any(axis=1)                     # (N,) any constraint violated
    total_pos = np.maximum(g, 0.0).sum(axis=1)             # (N,) S = sum_j g_j^+

    rate = _mean_ci(infeasible.astype(float), ci, n_boot, seed + 1)
    magnitude = _mean_ci(total_pos, ci, n_boot, seed + 2)
    return {
        "violation_rate": rate["value"],
        "violation_rate_ci": [rate["ci_lower"], rate["ci_upper"]],
        "mean_violation": magnitude["value"],
        "mean_violation_ci": [magnitude["ci_lower"], magnitude["ci_upper"]],
        "per_constraint_rate": (g > 0.0).mean(axis=0).tolist(),
        "n_scenarios": int(n_scenarios),
        "seed": int(seed),
        "dist": dist,
        "dist_params": dict(dist_params or {}),
    }
