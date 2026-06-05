"""
Numeric cross-checks for the E2 proofs against the closed-form implementation.

Each proof in this directory asserts that its stated formula matches
``hardness_fechado.py``. This script makes those assertions *falsifiable*:

  * (IH-F)  — the generalized Irwin-Hall CDF, vs. GeneralizedUniformSum.F
  * (IH-int)— the integral of that CDF,        vs. GeneralizedUniformSum.integral_F_0_T
  * (IH-F) vs. an independent Monte-Carlo estimate of Pr(Y <= t)
  * boundedness eta in [0,1] (weighted & aggregated) on random + farmer instances
  * (MVI)   — mean-violation identity eta_j = 1 - E[Z^+]/beta (02-recovery Lemma 0)
  * monotonicity direction vs. uncertainty width, by sign of nominal violation (03-monotonicity)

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
from hardness_com_sampling import compute_hardness_from_violations  # noqa: E402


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


def check_identity(rng, trials=400, N=300_000, tol=5e-3):
    """(MVI): eta_j = 1 - E[Z_j^+]/beta_j for a single constraint (02-recovery Lemma 0)."""
    worst = 0.0
    for _ in range(trials):
        n = rng.integers(1, 4)
        x = rng.uniform(0, 5, size=n)
        a_lo = rng.uniform(-3, 1, size=n); a_hi = a_lo + rng.uniform(0, 3, size=n)
        b_lo = rng.uniform(-5, 5); b_hi = b_lo + rng.uniform(0, 3)
        calc = OPUUHardness([LPIntervalConstraint(a_lo, a_hi, b_lo, b_hi)], weights=np.array([1.0]))
        eta = calc.hardness(x, mode="weighted")["eta"]
        beta = max(float(a_hi @ x - b_lo), 0.0)
        A = np.column_stack([rng.uniform(a_lo[i], a_hi[i], size=N) for i in range(n)])
        Z = A @ x - rng.uniform(b_lo, b_hi, size=N)
        ident = 1.0 if beta == 0.0 else 1.0 - np.mean(np.maximum(Z, 0.0)) / beta
        worst = max(worst, abs(ident - eta))
    assert worst < tol, f"(MVI) off by {worst}"
    return worst


def check_monotonicity(rng, tol=1e-9):
    """Proposition 03: sign(d eta / d width) = -sign(nominal violation mu). Both branches."""
    def eta_of_s(center_a, half_a, x, center_b, half_b, s):
        c = LPIntervalConstraint(center_a - s * half_a, center_a + s * half_a,
                                 center_b - s * half_b, center_b + s * half_b)
        return OPUUHardness([c], weights=np.array([1.0])).hardness(x, mode="weighted")["eta"]

    cases = []
    for _ in range(40):
        n = rng.integers(1, 4)
        x = rng.uniform(0.1, 4, size=n)
        center_a = rng.uniform(-2, 2, size=n); half_a = rng.uniform(0.1, 1.0, size=n)
        center_b = rng.uniform(-3, 3); half_b = rng.uniform(0.1, 1.0)
        mu = float(center_a @ x - center_b)
        ss = np.linspace(0.05, 8, 25)
        etas = [eta_of_s(center_a, half_a, x, center_b, half_b, s) for s in ss]
        if mu <= 0:  # nominal feasible -> eta non-increasing
            ok = all(etas[i + 1] <= etas[i] + tol for i in range(len(etas) - 1))
        else:        # nominal infeasible -> eta non-decreasing
            ok = all(etas[i + 1] >= etas[i] - tol for i in range(len(etas) - 1))
        cases.append(ok)
        assert ok, f"monotonicity direction violated at mu={mu}: {np.round(etas,4)}"

    # Weighted MULTI-constraint: H = sum p_j eta_j must be non-increasing when every mu_j <= 0
    # (the actual Proposition 3 statement -- the single-constraint loop alone gave false assurance).
    n_multi = 0
    for _ in range(120):
        n = rng.integers(1, 4); m = rng.integers(2, 4)
        x = rng.uniform(0.1, 4, size=n)
        cs = [_centered_spec(rng, n) for _ in range(m)]
        if any(float(c[0] @ x - c[2]) > 0 for c in cs):  # require all mu_j <= 0
            continue
        n_multi += 1
        w = np.ones(m) / m
        hs = [OPUUHardness(_build_centered(cs, s), weights=w).hardness(x, mode="weighted")["eta"]
              for s in np.linspace(0.05, 8, 25)]
        assert all(hs[i + 1] <= hs[i] + 1e-9 for i in range(len(hs) - 1)), \
            f"weighted multi-constraint H not non-increasing: {np.round(hs, 4)}"
    return sum(cases), len(cases), n_multi


def _centered_spec(rng, n):
    """A constraint specified by interval midpoints + half-widths (for centered enlargement)."""
    return (rng.uniform(-2, 2, size=n), rng.uniform(0.1, 1.0, size=n),  # center_a, half_a
            float(rng.uniform(-3, 3)), float(rng.uniform(0.1, 1.0)))     # center_b, half_b


def _build_centered(specs, s):
    return [LPIntervalConstraint(ca - s * ha, ca + s * ha, cb - s * hb, cb + s * hb)
            for (ca, ha, cb, hb) in specs]


def check_monotonicity_aggregated(rng, trials=400):
    """Proposition 03 (Remark): the AGGREGATED engine is NOT monotone in width, even when every
    mu_j <= 0. Confirms counterexamples exist (locks in the negative result so CI reflects reality
    and a future engine change is not mistaken for a fix)."""
    tested = violations = 0
    example = None
    for _ in range(trials):
        n = rng.integers(1, 4); m = rng.integers(2, 4)
        x = rng.uniform(0.1, 4, size=n)
        cs = [_centered_spec(rng, n) for _ in range(m)]
        if any(float(c[0] @ x - c[2]) > 0 for c in cs):  # all nominally feasible mu_j <= 0
            continue
        tested += 1
        ea = [OPUUHardness(_build_centered(cs, s)).hardness(x, mode="aggregated")["eta"]
              for s in np.linspace(0.05, 8, 25)]
        if any(ea[i + 1] > ea[i] + 1e-9 for i in range(len(ea) - 1)):
            violations += 1
            if example is None:
                example = [round(v, 3) for v in ea[:8]]
    # The negative result: among nominally-feasible instances, aggregated monotonicity MUST fail
    # on a non-trivial fraction. If this assertion ever fails, the engine/definition changed.
    assert violations > 0, "expected aggregated-engine non-monotonicity but found none"
    return tested, violations, example


def _rand_constraints(rng, n, m):
    cons = []
    for _ in range(m):
        a_lo = rng.uniform(-3, 1, size=n); a_hi = a_lo + rng.uniform(0.1, 3, size=n)
        b_lo = rng.uniform(-5, 5); b_hi = b_lo + rng.uniform(0.1, 3)
        cons.append(LPIntervalConstraint(a_lo, a_hi, b_lo, b_hi))
    return cons


def check_affine(rng, trials=60, tol=1e-9):
    """Proposition 04: scaling/variable-rescale invariant; translation / non-uniform not."""
    inv_scale = inv_var = inv_uni = 0.0
    broke_trans = broke_nonuni = 0.0  # track the LARGEST change: a counterexample suffices
    for _ in range(trials):
        n = rng.integers(1, 4); m = rng.integers(2, 4)
        x = rng.uniform(0.1, 4, size=n)
        cons = _rand_constraints(rng, n, m)
        w = rng.dirichlet(np.ones(m))
        calc = OPUUHardness(cons, weights=w)
        eta_w = calc.hardness(x, mode="weighted")["eta"]
        eta_a = calc.hardness(x, mode="aggregated")["eta"]
        lam = rng.uniform(0.2, 5, size=m)
        cons_s = [LPIntervalConstraint(c.a_lo * lam[j], c.a_hi * lam[j], c.b_lo * lam[j], c.b_hi * lam[j])
                  for j, c in enumerate(cons)]
        # (a) weighted invariant under per-constraint scaling
        eta_ws = OPUUHardness(cons_s, weights=w).hardness(x, mode="weighted")["eta"]
        inv_scale = max(inv_scale, abs(eta_ws - eta_w))
        # (b) variable rescaling invariant (x_i*g, a/g)
        g = rng.uniform(0.3, 3, size=n)
        cons_v = [LPIntervalConstraint(c.a_lo / g, c.a_hi / g, c.b_lo, c.b_hi) for c in cons]
        inv_var = max(inv_var, abs(OPUUHardness(cons_v, weights=w).hardness(x * g, mode="weighted")["eta"] - eta_w))
        # (c) aggregated invariant under uniform scaling, NOT under non-uniform
        lu = rng.uniform(0.2, 5)
        cons_u = [LPIntervalConstraint(c.a_lo * lu, c.a_hi * lu, c.b_lo * lu, c.b_hi * lu) for c in cons]
        inv_uni = max(inv_uni, abs(OPUUHardness(cons_u).hardness(x, mode="aggregated")["eta"] - eta_a))
        broke_nonuni = max(broke_nonuni, abs(OPUUHardness(cons_s).hardness(x, mode="aggregated")["eta"] - eta_a))
        # (d) translation NOT invariant
        cons_t = [LPIntervalConstraint(c.a_lo, c.a_hi, c.b_lo - 2.0, c.b_hi - 2.0) for c in cons]
        broke_trans = max(broke_trans, abs(OPUUHardness(cons_t, weights=w).hardness(x, mode="weighted")["eta"] - eta_w))
    assert inv_scale < tol, f"per-constraint scaling not invariant: {inv_scale}"
    assert inv_var < tol, f"variable rescaling not invariant: {inv_var}"
    assert inv_uni < tol, f"uniform scaling not invariant: {inv_uni}"
    assert broke_trans > 1e-3, "translation unexpectedly invariant (no counterexample found)"
    assert broke_nonuni > 1e-4, "non-uniform aggregated scaling unexpectedly invariant (no counterexample)"
    return inv_scale, inv_var, inv_uni


def _eta_single(a_lo, a_hi, b):
    c = LPIntervalConstraint(np.array([a_lo]), np.array([a_hi]), b, b)
    return OPUUHardness([c], weights=np.array([1.0])).hardness(np.array([1.0]), mode="weighted")["eta"]


def check_continuity(rng, tol=1e-9):
    """Proposition 05: continuity on beta>0; boundary L<0 -> eta->1; proportional collapse -> const<1."""
    # (1) continuity on beta>0: small data perturbation -> small eta change
    n, m = 3, 3
    x = rng.uniform(0.5, 4, size=n)
    cons = _rand_constraints(rng, n, m)
    calc = OPUUHardness(cons, weights=np.ones(m) / m)
    base = calc.hardness(x, mode="weighted")["eta"]
    worst = 0.0
    for eps in (1e-3, 1e-4, 1e-5):
        cons_p = [LPIntervalConstraint(c.a_lo + eps, c.a_hi + eps, c.b_lo, c.b_hi) for c in cons]
        worst = max(worst, abs(OPUUHardness(cons_p, weights=np.ones(m) / m).hardness(x, mode="weighted")["eta"] - base))
    assert worst < 1e-1, f"eta not continuous on beta>0: jump {worst}"
    # (2) L<0 fixed, beta->0  => eta->1
    etas_fixed = [_eta_single(-1.0, beta, 0.0) for beta in (0.1, 0.01, 1e-3, 1e-4)]
    assert etas_fixed[-1] > 0.999 and all(etas_fixed[i] < etas_fixed[i + 1] for i in range(len(etas_fixed) - 1)), etas_fixed
    # (3) proportional collapse [-beta,beta]: eta == 3/4 for all beta (limit != 1)
    etas_prop = [_eta_single(-beta, beta, 0.0) for beta in (0.5, 0.1, 1e-3)]
    assert max(abs(e - 0.75) for e in etas_prop) < 1e-9, etas_prop
    return worst, etas_fixed[-1], etas_prop[-1]


def _sample_violations(rng, cons, x, N):
    """(N, m) matrix g_{kj} = sum_i a_ji x_i - b_j by sampling each interval uniformly."""
    cols = []
    for c in cons:
        n = c.a_lo.size
        A = np.column_stack([rng.uniform(c.a_lo[i], c.a_hi[i], size=N) for i in range(n)])
        cols.append(A @ x - rng.uniform(c.b_lo, c.b_hi, size=N))
    return np.column_stack(cols)


def check_aggregated(rng, trials=40, N=400_000, tol=4e-3):
    """Theorem 07: closed-form aggregated eta == 1 - E[S]/B (aggregate MVI) on m>=2 instances."""
    worst = 0.0
    for _ in range(trials):
        n = rng.integers(1, 4); m = rng.integers(2, 4)
        x = rng.uniform(0.1, 4, size=n)
        cons = _rand_constraints(rng, n, m)
        eta = OPUUHardness(cons).hardness(x, mode="aggregated")["eta"]
        V = _sample_violations(rng, cons, x, N)
        S = np.maximum(V, 0.0).sum(axis=1)
        B = sum(max(float(c.a_hi @ x - c.b_lo), 0.0) for c in cons)
        mvi = 1.0 if B == 0.0 else 1.0 - S.mean() / B
        worst = max(worst, abs(eta - mvi))
    assert worst < tol, f"aggregated eta vs 1-E[S]/B off by {worst}"
    return worst


def check_mc_consistency(rng, tol=2e-2):
    """Theorem 08: sampling estimator -> closed-form aggregated eta as N grows."""
    n, m = 2, 3
    x = rng.uniform(0.5, 3, size=n)
    cons = _rand_constraints(rng, n, m)
    eta_cf = OPUUHardness(cons).hardness(x, mode="aggregated")["eta"]
    errs = []
    for N in (2_000, 20_000, 200_000):
        V = _sample_violations(rng, cons, x, N)
        eta_hat = float(np.asarray(compute_hardness_from_violations(V)["hardness"]).item())
        errs.append(abs(eta_hat - eta_cf))
    # error should shrink with N and be small at the largest N
    assert errs[-1] < tol, f"sampling eta not converging to closed form: {errs} (cf={eta_cf})"
    return eta_cf, errs


def main():
    rng = np.random.default_rng(20260605)
    eF, eInt = check_irwin_hall(rng)
    mc = check_ih_vs_montecarlo(rng)
    lo, hi = check_boundedness(rng)
    mvi = check_identity(rng)
    nmono, tmono, nmulti = check_monotonicity(rng)
    agg_tested, agg_viol, agg_ex = check_monotonicity_aggregated(rng)
    a_s, a_v, a_u = check_affine(rng)
    c_pert, c_fixed, c_prop = check_continuity(rng)
    agg = check_aggregated(rng)
    eta_cf, mc_errs = check_mc_consistency(rng)
    print("E2 proof cross-checks — all passed")
    print(f"  (IH-F)   vs code         max abs err = {eF:.2e}")
    print(f"  (IH-int) vs code         max abs err = {eInt:.2e}")
    print(f"  (IH-F)   vs Monte-Carlo  max abs err = {mc:.2e}")
    print(f"  boundedness eta range observed       = [{lo:.4f}, {hi:.4f}] (must be within [0,1])")
    print(f"  (MVI) eta=1-E[Z+]/beta   max abs err = {mvi:.2e}")
    print(f"  monotonicity (weighted)  {nmono}/{tmono} single match sign(-mu); "
          f"{nmulti} multi-constraint nominally-feasible all non-increasing")
    print(f"  monotonicity (aggregated) NON-monotone as expected: {agg_viol}/{agg_tested} "
          f"nominally-feasible instances violate (e.g. {agg_ex})")
    print(f"  affine invariance        scale={a_s:.1e} var={a_v:.1e} uniform={a_u:.1e} (all ~0)")
    print(f"  continuity               beta>0 jump={c_pert:.1e}; L<0 boundary eta={c_fixed:.4f}->1; "
          f"degenerate collapse eta={c_prop:.4f} (=0.75, !=1 => discontinuity)")
    print(f"  aggregated eta=1-E[S]/B  max abs err = {agg:.2e}")
    print(f"  MC consistency           eta_cf={eta_cf:.4f}, |eta_hat-eta_cf| over N=[2e3,2e4,2e5] = "
          f"[{', '.join(f'{e:.1e}' for e in mc_errs)}]")


if __name__ == "__main__":
    main()
