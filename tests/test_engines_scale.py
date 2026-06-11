"""E0 scale gate: the linear aggregated path must make CVRP-scale exact hardness cheap.

The referee's Major 4: eta_agg = 1 - (sum_j E[Z_j+]) / (sum_j beta_j) needs only the m
per-constraint truncated means (linearity of expectation), so with K_j = 1 uncertain term
per constraint (the CVRP regimes) the exact aggregated hardness at m ~ 100 is O(m) — the
old "2^m intractable" justification for sampling is retracted. This test pins that claim
to wall-clock reality and to the exponential cross-validation path on a small prefix.
"""
from __future__ import annotations

import sys
import time
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from hardness_fechado import LPIntervalConstraint, OPUUHardness  # noqa: E402


def _k1_constraints(m: int):
    """m constraints, each with a single uncertain coefficient (K_j = 1)."""
    rng = np.random.default_rng(20260605)
    cons = []
    for _ in range(m):
        lo = rng.uniform(0.2, 0.8)
        width = rng.uniform(0.2, 1.0)
        b = rng.uniform(0.5, 1.5)
        cons.append(LPIntervalConstraint(np.array([lo]), np.array([lo + width]), b, b))
    return cons


def test_aggregated_linear_cvrp_scale():
    """Exact eta_agg at m=100, K_j=1 must be milliseconds, not 2^100."""
    calc = OPUUHardness(_k1_constraints(100))
    x = np.array([1.0])
    t0 = time.perf_counter()
    res = calc.hardness(x, mode="aggregated")
    elapsed = time.perf_counter() - t0
    assert 0.0 <= res["eta"] <= 1.0
    assert len(res["expected_violation_per_constraint"]) == 100
    # Generous bound for loaded CI machines; locally this runs in ~1-2 ms.
    assert elapsed < 0.2, f"linear aggregated path took {elapsed:.3f}s at m=100"


def test_aggregated_linear_equals_fs_small():
    """The linear path and the explicit-F_S path are the same measure (m <= 6)."""
    rng = np.random.default_rng(7)
    for m in (2, 4, 6):
        cons = _k1_constraints(m)
        calc = OPUUHardness(cons)
        x = np.array([float(rng.uniform(0.5, 2.0))])
        lin = calc.hardness(x, mode="aggregated")["eta"]
        fs = calc.hardness(x, mode="aggregated_fs")["eta"]
        assert lin == pytest.approx(fs, abs=1e-9)


def test_aggregated_fs_guard():
    """The cross-validation path refuses exponential blowups instead of hanging."""
    # 13 constraints, all with beta_j > 0 (active), exceeding the guard of 12.
    cons = [
        LPIntervalConstraint(np.array([0.5]), np.array([1.5]), 0.1, 0.1)
        for _ in range(13)
    ]
    calc = OPUUHardness(cons)
    with pytest.raises(ValueError, match="aggregated_fs"):
        calc.hardness(np.array([1.0]), mode="aggregated_fs")
