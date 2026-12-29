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

import zlib
from typing import Any, Dict, Tuple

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


# ---------------------------------------------------------------------------
# Misspecified evaluation distributions (revision R1, referee Major 3).
#
# Hardness and every baseline keep integrating/scoring the *interval model*
# (uniform-independent reference measure); only the Monte-Carlo *oracle* draws
# from these alternatives, so the campaign measures how each measure's validity
# degrades when the evaluation measure is misspecified. All distributions are
# supported on the same box (draws are coordinates U in [0,1] mapped through
# lb + (ub - lb) * U), so worst cases and feasibility classes are unchanged.
# ---------------------------------------------------------------------------

# The committed registry the experiments iterate over (name -> sampler kwargs).
EVAL_DISTS: Dict[str, Dict[str, Any]] = {
    "uniform": {"dist": "uniform"},
    # Independent truncated normals centered at the midpoint: peaked (sigma = width/6)
    # and broad (sigma = width/3), sigma being the sd BEFORE truncation; the sd of the
    # truncated law is 0.164 * width and 0.248 * width. Misspecified shape, correct support/independence.
    "truncnorm_peaked": {"dist": "truncnorm", "sigma_scale": 1.0 / 6.0},
    "truncnorm_broad": {"dist": "truncnorm", "sigma_scale": 1.0 / 3.0},
    # Gaussian one-factor copula with *uniform marginals preserved*: every marginal
    # the closed form uses is correct; only the independence (within and across
    # rows) is wrong — the surgical test of the independence commitment.
    "copula_r05": {"dist": "factor_copula", "rho": 0.5},
    "copula_r09": {"dist": "factor_copula", "rho": 0.9},
    # Adversarial mixture: with probability eps a scenario is drawn from the worst
    # decile of every interval (high A, low b) instead of uniformly.
    "adversarial_e10": {"dist": "adversarial", "eps": 0.10},
    "adversarial_e25": {"dist": "adversarial", "eps": 0.25},
}


def dist_seed(master_seed: int, dist_name: str) -> int:
    """Deterministic per-distribution seed: master + CRC32(name) mod 1e6 (stable
    across processes/platforms, unlike the salted built-in hash). Registered in
    REPRODUCE.md's seed registry."""
    return int(master_seed + zlib.crc32(dist_name.encode("utf-8")) % 1_000_000)


def _u_uniform(rng: np.random.Generator, shape: Tuple[int, ...]) -> np.ndarray:
    return rng.random(shape)


def _u_truncnorm(rng: np.random.Generator, shape: Tuple[int, ...], sigma_scale: float) -> np.ndarray:
    """Truncated normal on [0,1] in U-space (mean 0.5; sigma_scale is the sd of the normal
    before truncation, so the actual sd is smaller); mapped to the box, mean = midpoint."""
    from scipy.stats import truncnorm

    a = (0.0 - 0.5) / sigma_scale
    b = (1.0 - 0.5) / sigma_scale
    return truncnorm.rvs(a, b, loc=0.5, scale=sigma_scale, size=shape, random_state=rng)


def _u_factor_copula(
    rng: np.random.Generator, n_scenarios: int, m: int, n: int, rho: float
) -> Tuple[np.ndarray, np.ndarray]:
    """One global Gaussian factor per scenario, shared by every coefficient (A and b,
    across rows): z = sqrt(rho) F + sqrt(1-rho) eps, U = Phi(z). Marginals stay
    exactly Uniform[0,1]; the correlation is the misspecification."""
    from scipy.stats import norm

    if not 0.0 <= rho < 1.0:
        raise ValueError("rho must be in [0, 1).")
    factor = rng.standard_normal((n_scenarios, 1, 1))
    eps_A = rng.standard_normal((n_scenarios, m, n))
    eps_b = rng.standard_normal((n_scenarios, m))
    z_A = np.sqrt(rho) * factor + np.sqrt(1.0 - rho) * eps_A
    z_b = np.sqrt(rho) * factor[:, :, 0] + np.sqrt(1.0 - rho) * eps_b
    return norm.cdf(z_A), norm.cdf(z_b)


def sample_scenarios_dist(
    problem: Problem,
    n_scenarios: int,
    seed: int,
    dist: str = "uniform",
    **params: Any,
) -> Tuple[np.ndarray, np.ndarray]:
    """Draw ``(A, b)`` from one of the registered evaluation distributions, all
    supported on the interval box. ``dist="uniform"`` delegates to
    ``sample_scenarios`` and is byte-identical to it. Deterministic given ``seed``."""
    if dist == "uniform":
        return sample_scenarios(problem, n_scenarios, seed)
    if n_scenarios < 1:
        raise ValueError("n_scenarios must be >= 1.")
    rng = np.random.default_rng(seed)
    m, n = problem.m, problem.n

    if dist == "truncnorm":
        sigma_scale = float(params.get("sigma_scale", 1.0 / 6.0))
        U_A = _u_truncnorm(rng, (n_scenarios, m, n), sigma_scale)
        U_b = _u_truncnorm(rng, (n_scenarios, m), sigma_scale)
    elif dist == "factor_copula":
        rho = float(params.get("rho", 0.5))
        U_A, U_b = _u_factor_copula(rng, n_scenarios, m, n, rho)
    elif dist == "adversarial":
        eps = float(params.get("eps", 0.10))
        if not 0.0 <= eps <= 1.0:
            raise ValueError("eps must be in [0, 1].")
        U_A = _u_uniform(rng, (n_scenarios, m, n))
        U_b = _u_uniform(rng, (n_scenarios, m))
        bad = rng.random(n_scenarios) < eps
        # Worst decile: A at the top of its interval (large violations for x >= 0),
        # b at the bottom (tight right-hand side).
        U_A[bad] = 0.9 + 0.1 * rng.random((int(bad.sum()), m, n))
        U_b[bad] = 0.1 * rng.random((int(bad.sum()), m))
    else:
        raise ValueError(
            f"unknown evaluation distribution {dist!r}; registered: "
            f"{sorted({v['dist'] for v in EVAL_DISTS.values()})}"
        )

    A = problem.lb_A + (problem.ub_A - problem.lb_A) * U_A
    b = problem.lb_b + (problem.ub_b - problem.lb_b) * U_b
    return A, b


def violation_tensor(problem: Problem, x: np.ndarray, A: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Per-scenario, per-constraint violations ``g_{k,j} = (A_k x - b_k)_j``; shape
    ``(n_scenarios, m)``. ``g <= 0`` means the constraint is satisfied in that scenario."""
    x = np.asarray(x, dtype=float).reshape(-1)
    if x.shape[0] != problem.n:
        raise ValueError(f"solution has {x.shape[0]} entries, expected {problem.n}.")
    return problem.snap(np.einsum("kmn,n->km", A, x) - b, x)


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
