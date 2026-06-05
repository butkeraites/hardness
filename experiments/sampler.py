"""Scenario sampler over the interval uncertainty set (backlog E5-S02).

Draws coefficient realizations ``(A, b)`` uniformly from the box
``A in [lb_A, ub_A]``, ``b in [lb_b, ub_b]`` — the shared substrate for the
Monte-Carlo ground truth (E5-S03), the sampling hardness engine, and the bw/chance
baselines. Fully seeded: the same seed reproduces the same draws (assertion-tested),
and a train/test split supports the out-of-sample evaluation H3 (E6-S03).

The draw convention matches ``hardness_service/engines.py`` and
``hardness_com_sampling`` so the empirical and closed-form sides stay comparable:
``A = lb_A + (ub_A - lb_A) * U``, ``U ~ Uniform[0,1)``.
"""

from __future__ import annotations

from typing import Tuple

import numpy as np

from baselines import Problem


def sample_scenarios(problem: Problem, n_scenarios: int, seed: int) -> Tuple[np.ndarray, np.ndarray]:
    """Draw ``n_scenarios`` realizations from the box. Returns ``(A, b)`` with shapes
    ``(n_scenarios, m, n)`` and ``(n_scenarios, m)``. Deterministic given ``seed``."""
    if n_scenarios < 1:
        raise ValueError("n_scenarios must be >= 1.")
    rng = np.random.default_rng(seed)
    m, n = problem.m, problem.n
    A = problem.lb_A + (problem.ub_A - problem.lb_A) * rng.random((n_scenarios, m, n))
    b = problem.lb_b + (problem.ub_b - problem.lb_b) * rng.random((n_scenarios, m))
    return A, b


def violation_tensor(problem: Problem, x: np.ndarray, A: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Per-scenario, per-constraint violations ``g_{k,j} = (A_k x - b_k)_j``; shape
    ``(n_scenarios, m)``. ``g <= 0`` means the constraint is satisfied in that scenario."""
    x = np.asarray(x, dtype=float).reshape(-1)
    if x.shape[0] != problem.n:
        raise ValueError(f"solution has {x.shape[0]} entries, expected {problem.n}.")
    return np.einsum("kmn,n->km", A, x) - b


def train_test_split(
    problem: Problem, n_scenarios: int, seed: int, test_frac: float = 0.5
) -> Tuple[Tuple[np.ndarray, np.ndarray], Tuple[np.ndarray, np.ndarray]]:
    """Draw ``n_scenarios`` and split into ``(train, test)`` scenario sets (for H3).
    Each is an ``(A, b)`` pair; the split is deterministic given ``seed``."""
    if not 0.0 < test_frac < 1.0:
        raise ValueError("test_frac must be in (0, 1).")
    A, b = sample_scenarios(problem, n_scenarios, seed)
    n_test = int(round(n_scenarios * test_frac))
    n_test = min(max(n_test, 1), n_scenarios - 1)
    test = (A[:n_test], b[:n_test])
    train = (A[n_test:], b[n_test:])
    return train, test
