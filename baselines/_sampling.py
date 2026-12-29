"""Internal Monte-Carlo helper for the sampling-based baselines (chance-ε, bw).

Kept inside ``baselines`` so the scorer package stays independent of ``experiments``
(the dependency runs experiments -> baselines, not the reverse). Same draw convention
as ``experiments/sampler.py`` and ``hardness_service``: A ~ U[lb_A, ub_A], b ~ U[lb_b, ub_b].
The scorers call this with fixed defaults so ``score(problem, x)`` stays deterministic.
"""

from __future__ import annotations

import numpy as np

from . import Problem

DEFAULT_SCENARIOS = 4000
DEFAULT_SEED = 20260607


def aggregate_violations(problem: Problem, x: np.ndarray,
                         n_scenarios: int = DEFAULT_SCENARIOS, seed: int = DEFAULT_SEED) -> np.ndarray:
    """Per-scenario aggregate positive violation S_k = sum_j (A_k x - b_k)_j^+ ; shape (n_scenarios,)."""
    x = np.asarray(x, dtype=float).reshape(-1)
    rng = np.random.default_rng(seed)
    m, n = problem.m, problem.n
    A = problem.lb_A + (problem.ub_A - problem.lb_A) * rng.random((n_scenarios, m, n))
    b = problem.lb_b + (problem.ub_b - problem.lb_b) * rng.random((n_scenarios, m))
    g = problem.snap(np.einsum("kmn,n->km", A, x) - b, x)
    return np.maximum(g, 0.0).sum(axis=1)
