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
  * the O(m) aggregated path == the exponential F_S path == 1 - E[S]/B (07-aggregated corollary)
  * per-constraint diagnostics: E[Z_j^+] = beta_j (1 - eta_j) and P(viol) = 1 - F_j(0)
  * mu = 0 boundary: eta invariant under centered width scaling (03-monotonicity edge case)
  * farmer regression pins (interval model + the manuscript's K=3 sugarcane variant)
  * properties survive nominally-INFEASIBLE x (referee Minor 4), incl. microgrid plans
  * structural Theta(2^K) term counts (09-complexity)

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
from hardness_fechado import (  # noqa: E402
    GeneralizedUniformSum,
    LPIntervalConstraint,
    OPUUHardness,
    microgrid_sizing_problem,
    powerset_indices,
)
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
    """Proposicao 03: sign(d eta / d width) = sign(mu) (mu = violacao nominal). Ambos os ramos.

    NB historico (R4): a forma simbolica desta docstring dizia `-sign(mu)` — a NEGACAO da lei —
    enquanto o assert testava so a direcao semantica (mu<=0 -> nao-crescente), que e a verdadeira.
    A formula exibida agora e testada EXECUTAVELMENTE abaixo (diferenca finita central): toda
    identidade exibida no paper deve ter um check que a avalia como formula, nao como prosa."""
    def eta_of_s(center_a, half_a, x, center_b, half_b, s):
        c = LPIntervalConstraint(center_a - s * half_a, center_a + s * half_a,
                                 center_b - s * half_b, center_b + s * half_b)
        return OPUUHardness([c], weights=np.array([1.0])).hardness(x, mode="weighted")["eta"]

    cases = []
    n_sign_checks = 0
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
        # A FORMULA exibida (Prop. 4): sign eta_j'(s) = sign(mu_j) onde E_j(s) != 0.
        # Diferenca finita central em pontos interiores; so pontua onde a derivada numerica
        # e claramente nao-nula (|.| > 1e-6), exatamente a clausula E_j(s) != 0 da proposicao.
        if abs(mu) > 1e-9:
            h = 1e-4
            for s0 in (1.0, 3.0, 6.0):
                d_num = (eta_of_s(center_a, half_a, x, center_b, half_b, s0 + h)
                         - eta_of_s(center_a, half_a, x, center_b, half_b, s0 - h)) / (2 * h)
                if abs(d_num) > 1e-6:
                    n_sign_checks += 1
                    assert np.sign(d_num) == np.sign(mu), \
                        f"sign law violated: sign(eta')={np.sign(d_num)} != sign(mu)={np.sign(mu)} " \
                        f"at mu={mu}, s={s0}, eta'={d_num}"
    assert n_sign_checks > 0, "sign-law finite-difference check never exercised"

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
    # (4) Caso 2 da prova nova (R4 cleanup): estritamente fortemente viavel, sup Z < 0
    #     => eta == 1 numa vizinhanca (perturbacoes pequenas mantem eta = 1 exatamente)
    for delta in (0.0, 1e-4, 1e-3):
        e2 = _eta_single(-2.0 + delta, -1.0 + delta, 0.0)
        assert e2 == 1.0, f"Case 2 (strictly strong) violated: eta={e2} at delta={delta}"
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


def check_aggregated_linear(rng, trials_per_m=3, n_mc=200_000, tol_fs=1e-9, tol_mc=5e-3):
    """07-aggregated corollary (the O(m) engine path; referee Q4): on random m in {2..6}
    instances, mode="aggregated" (linear, eta = 1 - sum_j E[Z_j^+] / sum_j beta_j) equals
    mode="aggregated_fs" (explicit F_S, exponential) EXACTLY, and both equal the Monte-Carlo
    1 - E[S]/B. The variable count is capped for large m only to keep the fs cross-check
    tractable (its cost is a product of per-constraint term counts)."""
    worst_fs = worst_mc = 0.0
    for m in range(2, 7):
        for _ in range(trials_per_m):
            n = 1 if m >= 5 else int(rng.integers(1, 4))
            x = rng.uniform(0.1, 4, size=n)
            cons = _rand_constraints(rng, n, m)
            calc = OPUUHardness(cons)
            eta_lin = calc.hardness(x, mode="aggregated")["eta"]
            eta_fs = calc.hardness(x, mode="aggregated_fs")["eta"]
            worst_fs = max(worst_fs, abs(eta_lin - eta_fs))
            V = _sample_violations(rng, cons, x, n_mc)
            S = np.maximum(V, 0.0).sum(axis=1)
            B = sum(max(float(c.a_hi @ x - c.b_lo), 0.0) for c in cons)
            mvi = 1.0 if B == 0.0 else 1.0 - S.mean() / B
            worst_mc = max(worst_mc, abs(eta_lin - mvi))
    assert worst_fs < tol_fs, f"O(m) aggregated path != F_S path: {worst_fs}"
    assert worst_mc < tol_mc, f"O(m) aggregated path vs MC 1-E[S]/B off by {worst_mc}"
    return worst_fs, worst_mc


def check_truncated_mean(rng, trials=30, N=200_000, tol_alg=1e-12, tol_mc=5e-3):
    """Per-constraint truncated mean: the engine's expected_violation_per_constraint must equal
    beta_j (1 - eta_j) algebraically (the per-constraint MVI as the engine reports it) AND match
    the Monte-Carlo mean(max(Z_j, 0)). The MC error is normalised by max(beta_j, 1) so the
    tolerance is meaningful at any scale (Z_j^+ in [0, beta_j])."""
    worst_alg = worst_mc = 0.0
    for _ in range(trials):
        n = int(rng.integers(1, 4)); m = int(rng.integers(2, 5))
        x = rng.uniform(0.1, 4, size=n)
        cons = _rand_constraints(rng, n, m)
        res = OPUUHardness(cons, weights=np.ones(m) / m).hardness(x, mode="weighted")
        e = np.asarray(res["expected_violation_per_constraint"], dtype=float)
        betas = np.asarray(res["betas"], dtype=float)
        etas = np.asarray(res["etas_per_constraint"], dtype=float)
        worst_alg = max(worst_alg, float(np.max(np.abs(e - betas * (1.0 - etas)))))
        V = _sample_violations(rng, cons, x, N)
        emp = np.maximum(V, 0.0).mean(axis=0)
        worst_mc = max(worst_mc, float(np.max(np.abs(e - emp) / np.maximum(betas, 1.0))))
    assert worst_alg < tol_alg, f"E[Z_j^+] != beta_j(1-eta_j): {worst_alg}"
    assert worst_mc < tol_mc, f"E[Z_j^+] vs MC mean(max(Z,0)) off by {worst_mc}"
    return worst_alg, worst_mc


def check_violation_probability(rng, trials=30, N=200_000, tol_exact=1e-12, tol_mc=5e-3):
    """Per-constraint violation probability: p_violation_per_constraint must equal 1 - F_j(0)
    (via GeneralizedUniformSum.pi_at_zero, rebuilt independently) and match the Monte-Carlo
    violation fraction mean(Z_j > 0)."""
    worst_exact = worst_mc = 0.0
    for _ in range(trials):
        n = int(rng.integers(1, 4)); m = int(rng.integers(2, 5))
        x = rng.uniform(0.1, 4, size=n)
        cons = _rand_constraints(rng, n, m)
        res = OPUUHardness(cons, weights=np.ones(m) / m).hardness(x, mode="weighted")
        p = np.asarray(res["p_violation_per_constraint"], dtype=float)
        for j, c in enumerate(cons):
            gus, _ = c.build_distribution(x)
            worst_exact = max(worst_exact, abs(p[j] - (1.0 - gus.pi_at_zero())))
        V = _sample_violations(rng, cons, x, N)
        emp = (V > 0.0).mean(axis=0)
        worst_mc = max(worst_mc, float(np.max(np.abs(p - emp))))
    assert worst_exact < tol_exact, f"P(viol) != 1 - F_j(0): {worst_exact}"
    assert worst_mc < tol_mc, f"P(viol) vs MC violation fraction off by {worst_mc}"
    return worst_exact, worst_mc


def check_mu_zero_constancy(rng, trials=40, tol=1e-9):
    """Proposition 03 boundary case mu_j = 0: a single-constraint centered family with nominal
    mean violation EXACTLY 0 (center_b := center_a @ x) has Z_s = s*Y in distribution for a fixed
    centered Y, so eta_j(s) = int_0^1 F_Y(u sup Y) du is CONSTANT across the width grid s."""
    worst = 0.0
    for _ in range(trials):
        n = int(rng.integers(1, 4))
        x = rng.uniform(0.1, 4, size=n)
        center_a = rng.uniform(-2, 2, size=n); half_a = rng.uniform(0.1, 1.0, size=n)
        half_b = float(rng.uniform(0.1, 1.0))
        center_b = float(center_a @ x)  # mu = center_a @ x - center_b = 0 exactly
        etas = []
        for s in np.linspace(0.05, 8, 25):
            c = LPIntervalConstraint(center_a - s * half_a, center_a + s * half_a,
                                     center_b - s * half_b, center_b + s * half_b)
            etas.append(OPUUHardness([c], weights=np.array([1.0])).hardness(x, mode="weighted")["eta"])
        worst = max(worst, max(etas) - min(etas))
    assert worst < tol, f"eta not constant on a mu=0 family: spread {worst}"
    return worst


def check_farmer_regression(tol=1e-9, tol_k3=5e-3):
    """Regression pins for the paper's running example.

    (a) INTERVAL-MODEL farmer (x = [100, 0, 50, 30, 300]), exactly as the engine computes it:
        eta_weighted = 0.6944444444444444, eta_agg = 0.7209302325581395 (the golden value, byte
        identical on the O(m) path), per-constraint etas [1, 1/3, 3/4], E[Z_j^+] = [0, 60, 300],
        P(viol) = [0, 1, 1/2].

    (b) The manuscript's K=3 sugarcane variant (the paper's interpretability illustration):
        constraint 6000 - v3*x3 <= 0 with v3 the AVERAGE of three independent uniforms
        U1~U[16,18], U2~U[18,21], U3~U[21,24] and x3 = 300. Then
            Z_3 = 6000 - x3 (U1+U2+U3)/3 = 6000 - 100 (U1+U2+U3),
        a sum of three independent uniforms with supports [-1800,-1600], [-2100,-1800],
        [-2400,-2100] (widths x3*2/3 = 200, x3*3/3 = 300, x3*3/3 = 300) plus the constant 6000,
        so Z_3 in [-300, 500] and beta_3 = 500. Encoded via LPIntervalConstraint with
        x = (100, 100, 100), a_i = -U_i intervals, b = -6000. Exact closed-form values
        eta_3 = 0.76296..., P(Z_3 > 0) = 0.75926..., matching the referee's own verification
        numbers eta_3 ~ 0.763 and P(Z_3 > 0) ~ 0.76."""
    calc = _farmer()
    x = np.array([100.0, 0.0, 50.0, 30.0, 300.0])
    rw = calc.hardness(x, mode="weighted")
    ra = calc.hardness(x, mode="aggregated")
    assert abs(rw["eta"] - 0.6944444444444444) < tol, rw["eta"]
    assert abs(ra["eta"] - 0.7209302325581395) < tol, ra["eta"]
    assert np.max(np.abs(np.asarray(rw["etas_per_constraint"]) - np.array([1.0, 1.0 / 3.0, 0.75]))) < tol
    assert np.max(np.abs(np.asarray(rw["expected_violation_per_constraint"]) - np.array([0.0, 60.0, 300.0]))) < tol
    assert np.max(np.abs(np.asarray(rw["p_violation_per_constraint"]) - np.array([0.0, 1.0, 0.5]))) < tol
    # the aggregated path must expose the SAME per-constraint diagnostics
    assert np.max(np.abs(np.asarray(ra["expected_violation_per_constraint"]) - np.array([0.0, 60.0, 300.0]))) < tol
    assert np.max(np.abs(np.asarray(ra["p_violation_per_constraint"]) - np.array([0.0, 1.0, 0.5]))) < tol

    c3 = LPIntervalConstraint(np.array([-18.0, -21.0, -24.0]),
                              np.array([-16.0, -18.0, -21.0]), -6000.0, -6000.0)
    r3 = OPUUHardness([c3], weights=np.array([1.0])).hardness(np.array([100.0, 100.0, 100.0]), mode="weighted")
    eta3 = float(np.asarray(r3["etas_per_constraint"])[0])
    p3 = float(np.asarray(r3["p_violation_per_constraint"])[0])
    assert abs(float(np.asarray(r3["betas"])[0]) - 500.0) < tol
    assert abs(eta3 - 0.763) < tol_k3, f"K=3 sugarcane eta_3 = {eta3}, expected ~0.763"
    assert abs(p3 - 0.76) < tol_k3, f"K=3 sugarcane P(Z_3>0) = {p3}, expected ~0.76"
    return rw["eta"], ra["eta"], eta3, p3


def _nominal_mean_violation(cons, x):
    """mu_j = E[Z_j] under the interval model: interval midpoints (nominal mean violation)."""
    return np.array([float(((c.a_lo + c.a_hi) / 2.0) @ x - (c.b_lo + c.b_hi) / 2.0) for c in cons])


def check_infeasible_x(rng, attempts=120, n_mc=8, N=150_000, tol=1e-9, tol_alg=1e-12, tol_mc=8e-3):
    """Referee Minor 4 (extend branch): boundedness, the mean-violation identity and
    per-constraint scale invariance must HOLD on nominally-INFEASIBLE x (mu_j > 0 for some j) —
    on random instances and on the nominally-infeasible plans of microgrid_sizing_problem()."""
    tested = mc_done = 0
    worst_alg = worst_scale = worst_mc = 0.0

    def _check_one(calc, cons, x):
        nonlocal worst_alg, worst_mc, mc_done
        res_w = calc.hardness(x, mode="weighted")
        res_a = calc.hardness(x, mode="aggregated")
        for eta in (res_w["eta"], res_a["eta"]):
            assert -tol <= eta <= 1 + tol, f"eta out of [0,1] on infeasible x: {eta}"
        e = np.asarray(res_w["expected_violation_per_constraint"], dtype=float)
        betas = np.asarray(res_w["betas"], dtype=float)
        etas = np.asarray(res_w["etas_per_constraint"], dtype=float)
        worst_alg = max(worst_alg, float(np.max(np.abs(e - betas * (1.0 - etas)))))
        if mc_done < n_mc:
            mc_done += 1
            V = _sample_violations(rng, cons, x, N)
            S = np.maximum(V, 0.0).sum(axis=1)
            B = float(betas.sum())
            mvi = 1.0 if B == 0.0 else 1.0 - S.mean() / B
            worst_mc = max(worst_mc, abs(res_a["eta"] - mvi))
        return res_w

    for _ in range(attempts):
        n = int(rng.integers(1, 4)); m = int(rng.integers(2, 4))
        x = rng.uniform(0.1, 4, size=n)
        cons = _rand_constraints(rng, n, m)
        if not np.any(_nominal_mean_violation(cons, x) > 0):
            continue
        tested += 1
        w = np.ones(m) / m
        res_w = _check_one(OPUUHardness(cons, weights=w), cons, x)
        lam = rng.uniform(0.2, 5, size=m)
        cons_s = [LPIntervalConstraint(c.a_lo * lam[j], c.a_hi * lam[j], c.b_lo * lam[j], c.b_hi * lam[j])
                  for j, c in enumerate(cons)]
        eta_ws = OPUUHardness(cons_s, weights=w).hardness(x, mode="weighted")["eta"]
        worst_scale = max(worst_scale, abs(eta_ws - res_w["eta"]))
    assert tested > 0, "no nominally-infeasible random instance generated (some mu_j > 0 required)"

    mg = microgrid_sizing_problem()
    mg_infeasible = []
    for name, xp in mg["plans"].items():
        if not np.any(_nominal_mean_violation(mg["constraints"], xp) > 0):
            continue
        mg_infeasible.append(name)
        mc_done = min(mc_done, n_mc - 1)  # always Monte-Carlo the microgrid plans
        _check_one(mg["calc"], mg["constraints"], xp)
    assert len(mg_infeasible) >= 1, "expected at least one nominally-infeasible microgrid plan"
    assert worst_alg < tol_alg, f"(MVI) broken on infeasible x: {worst_alg}"
    assert worst_scale < tol, f"per-constraint scale invariance broken on infeasible x: {worst_scale}"
    assert worst_mc < tol_mc, f"aggregated MVI vs MC on infeasible x off by {worst_mc}"
    return tested, mg_infeasible, worst_alg, worst_scale, worst_mc


def check_axioms(rng, trials=40, N=120_000, tol_affine=1e-9, tol_mc=8e-3):
    """Teorema thm:axioms (10-axioms.md, R4): checks de NIVEL DE ENGINE dos axiomas.

    (A3) afinidade de mistura a beta comum: duas restricoes de intervalo construidas com o
    MESMO beta (mesmos endpoints superiores escalados por x, b identico); a eta da mistura
    via E_mix[Z+] = lam*E_P + (1-lam)*E_Q (forma fechada por ramo, MVI) deve ser
    lam*eta_P + (1-lam)*eta_Q EXATAMENTE, e bater com Monte Carlo da mistura.
    (A4) proporcionalidade de severidade: escalar a lei por c mantendo o beta declarado
    multiplica 1-eta por c (via MVI: E[(cZ)+] = c E[Z+]).
    Contra-exemplos da Tabela tab:axioms: max e quantil NAO sao afins na testemunha
    (P=delta_beta, Q=delta_0).
    """
    worst_aff = 0.0
    worst_a4 = 0.0
    worst_mc = 0.0
    tested = 0
    for _ in range(trials):
        n = int(rng.integers(1, 4))
        x = rng.uniform(0.2, 3.0, size=n)
        # mesmo endpoint superior => mesmo sup Z = sum(a_hi*x) - b; shapes diferentes via a_lo
        a_hi = rng.uniform(0.5, 2.0, size=n)
        a_lo_P = a_hi - rng.uniform(0.2, 1.0, size=n)
        a_lo_Q = a_hi - rng.uniform(0.2, 1.0, size=n)
        b = float(rng.uniform(-1.0, 1.0))
        cP = LPIntervalConstraint(a_lo_P, a_hi, b, b)
        cQ = LPIntervalConstraint(a_lo_Q, a_hi, b, b)
        dP, _ = cP.build_distribution(x)
        dQ, _ = cQ.build_distribution(x)
        beta = float(np.maximum(a_hi * x, a_lo_P * x).sum() - b)  # = sup de ambos
        if beta <= 1e-9:
            continue
        tested += 1
        # E[Z+] fechado por ramo: beta*(1 - eta_j) via integral_F_0_T
        EP = beta - dP.integral_F_0_T(beta)  # E[Z+] = beta - int_0^beta F  (id. truncada)
        EQ = beta - dQ.integral_F_0_T(beta)
        etaP, etaQ = 1.0 - EP / beta, 1.0 - EQ / beta
        lam = float(rng.uniform(0.1, 0.9))
        eta_mix = 1.0 - (lam * EP + (1 - lam) * EQ) / beta
        worst_aff = max(worst_aff, abs(eta_mix - (lam * etaP + (1 - lam) * etaQ)))
        # (A4) NO ENGINE: escala os DADOS da restricao por c (lei de cZ), constroi a
        # distribuicao escalada e mede E[(cZ)+] pela integral fechada; contra o beta
        # DECLARADO (original), o deficit 1-eta deve sair multiplicado por c.
        c = float(rng.uniform(0.2, 0.9))
        cP_s = LPIntervalConstraint(c * a_lo_P, c * a_hi, c * b, c * b)
        dP_s, _ = cP_s.build_distribution(x)
        E_scaled = c * beta - dP_s.integral_F_0_T(c * beta)   # E[(cZ)+], engine
        deficit_scaled = E_scaled / beta                      # 1 - h(P o S_c^-1, beta)
        worst_a4 = max(worst_a4, abs(deficit_scaled - c * (1.0 - etaP)))
        # MC da mistura (uma amostra por trial para custo controlado)
        if tested <= 8:
            keep = rng.random(N) < lam
            AP = rng.uniform(a_lo_P, a_hi, size=(N, n))
            AQ = rng.uniform(a_lo_Q, a_hi, size=(N, n))
            Z = np.where(keep, AP @ x - b, AQ @ x - b)
            eta_mc = 1.0 - np.maximum(Z, 0.0).mean() / beta
            worst_mc = max(worst_mc, abs(eta_mc - eta_mix))
    assert tested > 0
    assert worst_aff < tol_affine, f"(A3) afinidade violada: {worst_aff}"
    assert worst_a4 < tol_affine, f"(A4) proporcionalidade violada: {worst_a4}"
    assert worst_mc < tol_mc, f"(A3) mistura vs MC: {worst_mc}"
    # contra-exemplos da tabela: max e quantil nao sao afins na testemunha delta_beta/delta_0
    beta_w = 2.0
    samples = np.array([beta_w] * 500 + [0.0] * 500)  # mistura 1/2-1/2
    assert max(beta_w, 0.0) != 0.5 * beta_w + 0.5 * 0.0        # sup nao e afim
    assert float(np.quantile(samples, 0.95)) == beta_w          # quantil da mistura = beta
    assert beta_w != 0.5 * beta_w + 0.5 * 0.0                   # != media dos quantis
    return tested, worst_aff, worst_a4, worst_mc


def check_gluing(rng, trials=30, tol=1e-9):
    """Secao de otimizacao (thm:opt-quasiconcave): os superniveis {eta_j >= tau} sao
    convexos INCLUSIVE atraves da fronteira de viabilidade forte ghat = 0 (colagem):
    para x_forte (ghat < 0) e x_exposto com eta(x_e) = tau como limiar, todo o segmento
    permanece no supernivel — o ponto de cruzamento tem psi_tau(x0) = phi(x0) = 0."""
    done = 0
    while done < trials:
        n = int(rng.integers(1, 4))
        ca = rng.uniform(-2, 2, size=n); ha = rng.uniform(0.1, 1.0, size=n)
        cb = float(rng.uniform(-3, 3)); hb = float(rng.uniform(0.1, 1.0))
        c = LPIntervalConstraint(ca - ha, ca + ha, cb - hb, cb + hb)
        calc = OPUUHardness([c], weights=np.array([1.0]))

        def ghat(x):
            return float(np.maximum(c.a_lo * x, c.a_hi * x).sum() - c.b_lo)

        def eta(x):
            if ghat(x) <= 0:
                return 1.0
            return float(calc.hardness(np.asarray(x, float), mode="weighted")["eta"])

        xs = xe = None
        for _ in range(200):
            x = rng.uniform(0, 4, size=n)
            g = ghat(x)
            if g < -1e-6 and xs is None:
                xs = x
            elif g > 1e-6 and xe is None and 0.0 < eta(x) < 1.0:
                xe = x
            if xs is not None and xe is not None:
                break
        if xs is None or xe is None:
            continue
        tau = eta(xe)
        for t in np.linspace(0.0, 1.0, 21):
            xm = t * xs + (1 - t) * xe
            assert eta(xm) >= tau - tol, \
                f"gluing violated: eta(mid)={eta(xm)} < tau={tau} at t={t}"
        done += 1
    return done


def check_criticality_gradient_identity(rng, trials=25, h=1e-5, tol=2e-4):
    """Secao de otimizacao (thm:opt-ratio, proof sketch), identidade EXIBIDA:
    nabla(phi/ghat) = (nabla phi - (1 - eta) abar)/ghat  no slab exposto, x > 0.
    LHS por diferenca finita central de rho = phi/ghat; RHS usa o abar ANALITICO
    (nabla ghat = a_hi em x > 0) e o eta da engine fechada — valida em conjunto
    nabla ghat = abar e a identidade da violacao media, como o paper exibe.
    O check KKT completo (otimo sob orcamento, razoes igualadas/desigualdade no
    canto) e o bloco T5 de experiments/eta_opt.py, gateado por tests/test_eta_opt."""
    worst = 0.0
    done = 0
    while done < trials:
        n = int(rng.integers(1, 4))
        ca = rng.uniform(-2, 2, size=n); ha = rng.uniform(0.1, 1.0, size=n)
        cb = float(rng.uniform(-3, 3)); hb = float(rng.uniform(0.1, 1.0))
        c = LPIntervalConstraint(ca - ha, ca + ha, cb - hb, cb + hb)
        calc = OPUUHardness([c], weights=np.array([1.0]))

        def ghat(x):
            return float(np.maximum(c.a_lo * x, c.a_hi * x).sum() - c.b_lo)

        def phi(x):
            g = ghat(x)
            if g <= 0:
                return 0.0
            return g * (1.0 - float(calc.hardness(np.asarray(x, float),
                                                  mode="weighted")["eta"]))

        x = rng.uniform(0.5, 4, size=n)
        g0 = ghat(x)
        if g0 <= 0.5:        # exige slab exposto com folga (rho diferenciavel)
            continue
        eta0 = 1.0 - phi(x) / g0
        lhs = np.zeros(n)
        for i in range(n):
            e = np.zeros(n); e[i] = h * max(1.0, abs(x[i]))
            lhs[i] = (phi(x + e) / ghat(x + e) - phi(x - e) / ghat(x - e)) / (2 * e[i])
        grad_phi = np.zeros(n)
        for i in range(n):
            e = np.zeros(n); e[i] = h * max(1.0, abs(x[i]))
            grad_phi[i] = (phi(x + e) - phi(x - e)) / (2 * e[i])
        rhs = (grad_phi - (1.0 - eta0) * c.a_hi) / g0
        err = float(np.abs(lhs - rhs).max() / max(np.abs(rhs).max(), 1e-9))
        worst = max(worst, err)
        assert err < tol, \
            f"criticality gradient identity violated: rel err {err:.2e} at x={x}"
        done += 1
    return done, worst


def check_complexity_counts():
    """09-complexity structural anchor: the closed form ranges over EXACTLY the 2^K subsets —
    powerset_indices(K) yields 2^K distinct subsets, and GeneralizedUniformSum holds them as
    two half-expansions (meet in the middle) whose sizes multiply to 2^K when all widths give
    distinct tau_J, for K = 1..4. Anchors the term count of (IH-F)."""
    k_max = 4
    for K in range(1, k_max + 1):
        subsets = list(powerset_indices(K))
        assert len(subsets) == 2 ** K, f"powerset_indices({K}) yielded {len(subsets)} != 2^{K}"
        assert len(set(subsets)) == 2 ** K, f"powerset_indices({K}) yielded duplicate subsets"
        gus = GeneralizedUniformSum(l=np.zeros(K), r=2.0 ** np.arange(K))
        n_terms = len(gus._sum.left) * sum(len(g) for g in gus._sum.right.values())
        assert n_terms == 2 ** K, f"GeneralizedUniformSum K={K}: {n_terms} terms != 2^{K}"
    return k_max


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
    lin_fs, lin_mc = check_aggregated_linear(rng)
    tm_alg, tm_mc = check_truncated_mean(rng)
    pv_exact, pv_mc = check_violation_probability(rng)
    mu0 = check_mu_zero_constancy(rng)
    f_w, f_a, f_eta3, f_p3 = check_farmer_regression()
    inf_n, inf_mg, inf_alg, inf_scale, inf_mc = check_infeasible_x(rng)
    ax_n, ax_aff, ax_a4, ax_mc = check_axioms(rng)
    cc_kmax = check_complexity_counts()
    glue_n = check_gluing(rng)
    crit_n, crit_err = check_criticality_gradient_identity(rng)
    print("E2 proof cross-checks — all passed")
    print(f"  gluing (thm:opt-quasiconcave) {glue_n} strong<->exposed segments in superlevel")
    print(f"  criticality grad identity     {crit_n} points, worst rel err = {crit_err:.2e}")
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
    print(f"  aggregated O(m) path     |lin - F_S| = {lin_fs:.2e} (exact); |lin - MC 1-E[S]/B| = {lin_mc:.2e}")
    print(f"  truncated mean E[Z_j^+]  = beta_j(1-eta_j): {tm_alg:.2e}; vs MC mean(max(Z,0)): {tm_mc:.2e}")
    print(f"  P(viol) = 1 - F_j(0)     exact = {pv_exact:.2e}; vs MC violation fraction = {pv_mc:.2e}")
    print(f"  mu=0 width constancy     max eta spread over s-grid = {mu0:.2e}")
    print(f"  farmer regression        eta_w={f_w:.16f}, eta_agg={f_a:.16f}; "
          f"K=3 sugarcane eta_3={f_eta3:.4f} (~0.763), P(Z_3>0)={f_p3:.4f} (~0.76)")
    print(f"  infeasible-x properties  {inf_n} random instances + microgrid plans {inf_mg}: "
          f"MVI={inf_alg:.1e}, scale={inf_scale:.1e}, MC={inf_mc:.1e}")
    print(f"  axioms (thm:axioms)      {ax_n} equal-beta pairs: (A3) affinity={ax_aff:.1e}, "
          f"(A4) severity={ax_a4:.1e}, mixture vs MC={ax_mc:.1e}")
    print(f"  complexity counts        2^K subsets and tau terms verified for K=1..{cc_kmax} (Theta(2^K))")


if __name__ == "__main__":
    main()
