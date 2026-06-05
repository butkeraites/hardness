"""
Numeric cross-checks for the E2 proofs against the closed-form implementation.

Each proof in this directory asserts that its stated formula matches
``hardness_fechado.py``. This script makes those assertions *falsifiable*:

  * (IH-F)  — the generalized Irwin-Hall CDF, vs. GeneralizedUniformSum.F
  * (IH-int)— the integral of that CDF,        vs. GeneralizedUniformSum.integral_F_0_T
  * (IH-F) vs. an independent Monte-Carlo estimate of Pr(Y <= t)
  * boundedness eta in [0,1] (weighted & aggregated) on random + farmer instances

Run from the repo root:  python docs/Study_of_hardness/proofs/check_proofs.py
Exit code 0 = all proofs agree with the code within tolerance.
"""
from __future__ import annotations
import math
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

# Import the closed-form module from the repo root regardless of CWD.
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from hardness_fechado import GeneralizedUniformSum, LPIntervalConstraint, OPUUHardness  # noqa: E402


def ih_F(l, r, t):
    """(IH-F): F_Y(t) = 1/(K! R) * sum_J (-1)^|J| [t - tau_J]_+^K, tau_J = L + sum_{k in J} r_k."""
    l = np.asarray(l, float); r = np.asarray(r, float)
    K = r.size; L = l.sum(); R = float(np.prod(r))
    total = 0.0
    for j in range(K + 1):
        for J in combinations(range(K), j):
            tau = L + (r[list(J)].sum() if J else 0.0)
            total += (-1.0) ** len(J) * max(t - tau, 0.0) ** K
    return total / (math.factorial(K) * R)


def ih_int_F(l, r, T):
    """(IH-int): int_0^T F = 1/(K! R (K+1)) sum_J (-1)^|J| ([T-tau]_+^{K+1} - [-tau]_+^{K+1})."""
    l = np.asarray(l, float); r = np.asarray(r, float)
    K = r.size; L = l.sum(); R = float(np.prod(r))
    total = 0.0
    for j in range(K + 1):
        for J in combinations(range(K), j):
            tau = L + (r[list(J)].sum() if J else 0.0)
            total += (-1.0) ** len(J) * (max(T - tau, 0.0) ** (K + 1) - max(-tau, 0.0) ** (K + 1))
    return total / (math.factorial(K) * R * (K + 1))


def check_irwin_hall(rng, trials=200, tol=1e-9):
    """(IH-F) and (IH-int) must reproduce GeneralizedUniformSum exactly (same closed form)."""
    max_err_F = max_err_int = 0.0
    for _ in range(trials):
        K = rng.integers(1, 5)
        l = rng.uniform(-5, 5, size=K)
        r = rng.uniform(0.1, 4.0, size=K)
        gus = GeneralizedUniformSum(l=l, r=r)
        lo, hi = l.sum(), l.sum() + r.sum()
        for t in rng.uniform(lo - 2, hi + 2, size=6):
            # GeneralizedUniformSum.F clamps to [0,1]; compare against the clamped (IH-F).
            max_err_F = max(max_err_F, abs(min(max(ih_F(l, r, t), 0.0), 1.0) - gus.F(t)))
        for T in rng.uniform(0, max(hi + 2, 1.0), size=4):
            max_err_int = max(max_err_int, abs(ih_int_F(l, r, T) - gus.integral_F_0_T(T)))
    assert max_err_F < tol, f"(IH-F) mismatch vs code: {max_err_F}"
    assert max_err_int < tol, f"(IH-int) mismatch vs code: {max_err_int}"
    return max_err_F, max_err_int


def check_ih_vs_montecarlo(rng, tol=3e-3):
    """(IH-F) must match an independent Monte-Carlo estimate of Pr(Y <= t)."""
    K = 3
    l = rng.uniform(-2, 2, size=K); r = rng.uniform(0.5, 3.0, size=K)
    N = 400_000
    samples = sum(rng.uniform(l[k], l[k] + r[k], size=N) for k in range(K))
    worst = 0.0
    for t in np.linspace(l.sum(), l.sum() + r.sum(), 7):
        worst = max(worst, abs(ih_F(l, r, t) - np.mean(samples <= t)))
    assert worst < tol, f"(IH-F) vs Monte-Carlo off by {worst}"
    return worst


def _farmer():
    a_lo = [np.array([-3.0, -1, 0, 0, 0]), np.array([0, 0, -3.6, -1, 0]), np.array([0, 0, 0, 0, -24.0])]
    a_hi = [np.array([-2.0, -1, 0, 0, 0]), np.array([0, 0, -2.4, -1, 0]), np.array([0, 0, 0, 0, -16.0])]
    b = [-200.0, -240.0, -6000.0]
    cons = [LPIntervalConstraint(a_lo[j], a_hi[j], b[j], b[j]) for j in range(3)]
    return OPUUHardness(cons, weights=np.array([1 / 3, 1 / 3, 1 / 3]))


def check_boundedness(rng, trials=300, tol=1e-9):
    """Proposition 01: eta in [0,1] for both engines, on random + farmer instances."""
    calc = _farmer()
    insts = []
    for _ in range(trials):
        x = rng.uniform(0, 200, size=5)
        insts.append(x)
    insts.append(np.array([100.0, 0, 50, 30, 300]))  # farmer's worked solution
    worst_lo = 1.0; worst_hi = 0.0
    for x in insts:
        for mode in ("weighted", "aggregated"):
            eta = calc.hardness(x, mode=mode)["eta"]
            worst_lo = min(worst_lo, eta); worst_hi = max(worst_hi, eta)
            assert -tol <= eta <= 1 + tol, f"eta out of [0,1]: {eta} (mode={mode}, x={x})"
    return worst_lo, worst_hi


def main():
    rng = np.random.default_rng(20260605)
    eF, eInt = check_irwin_hall(rng)
    mc = check_ih_vs_montecarlo(rng)
    lo, hi = check_boundedness(rng)
    print("E2 proof cross-checks — all passed")
    print(f"  (IH-F)   vs code         max abs err = {eF:.2e}")
    print(f"  (IH-int) vs code         max abs err = {eInt:.2e}")
    print(f"  (IH-F)   vs Monte-Carlo  max abs err = {mc:.2e}")
    print(f"  boundedness eta range observed       = [{lo:.4f}, {hi:.4f}] (must be within [0,1])")


if __name__ == "__main__":
    main()
