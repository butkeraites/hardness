"""CI gate for the E2 proofs: every closed form a proof claims to match the code
on is checked here, so a divergence between ``docs/Study_of_hardness/proofs/*.md``
and ``hardness_fechado.py`` fails the build.

The heavy Monte-Carlo checks run at reduced sample sizes here (CI speed); the
full-resolution sweep lives in ``check_proofs.py``'s ``main()`` for manual runs.
"""
import importlib.util
from pathlib import Path

import numpy as np
import pytest

# Load the proof-check module by path (it lives under docs/, not on the package path).
_CHECK_PATH = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "proofs" / "check_proofs.py"
_spec = importlib.util.spec_from_file_location("check_proofs", _CHECK_PATH)
checks = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(checks)


@pytest.fixture
def rng():
    return np.random.default_rng(20260605)


def test_irwin_hall_matches_code(rng):
    """(IH-F) and (IH-int) reproduce GeneralizedUniformSum exactly (06-irwin-hall.md)."""
    err_F, err_int = checks.check_irwin_hall(rng, trials=120)
    assert err_F < 1e-9 and err_int < 1e-9


def test_irwin_hall_matches_montecarlo(rng):
    """(IH-F) agrees with an independent Monte-Carlo CDF estimate (06-irwin-hall.md)."""
    assert checks.check_ih_vs_montecarlo(rng) < 3e-3


def test_boundedness(rng):
    """eta stays within [0,1], both engines, random + farmer instances (01-boundedness.md)."""
    lo, hi = checks.check_boundedness(rng, trials=200)
    assert lo >= -1e-9 and hi <= 1 + 1e-9


def test_mean_violation_identity(rng):
    """eta_j = 1 - E[Z^+]/beta_j (02-recovery.md Lemma 0)."""
    assert checks.check_identity(rng, trials=40, N=50_000, tol=8e-3) < 8e-3


def test_width_monotonicity_weighted(rng):
    """Weighted engine: sign(d eta/d width) = sign(mu) per constraint (eta' = -mu*E/beta^2 with
    E <= 0), and H non-increasing on nominally-feasible multi-constraint instances
    (03-monotonicity.md; paper Proposition 3). The displayed formula itself is exercised by a
    finite-difference sign check inside check_monotonicity (R4 corrective)."""
    n_ok, n_total, n_multi = checks.check_monotonicity(rng)
    assert n_ok == n_total and n_multi > 0


def test_characterization_axioms(rng):
    """Teorema thm:axioms (10-axioms.md, R4): afinidade de mistura a beta comum (engine +
    MC), proporcionalidade de severidade no engine, e os contra-exemplos de max/quantil
    da tabela tab:axioms."""
    tested, aff, a4, mc = checks.check_axioms(rng)
    assert tested > 0 and aff < 1e-9 and a4 < 1e-9 and mc < 8e-3


def test_width_monotonicity_aggregated_is_false(rng):
    """Regression for the audit finding: the AGGREGATED engine is NOT monotone in width even when
    every mu_j <= 0 (03-monotonicity.md Remark). Locks in the negative result so CI reflects reality
    rather than the old weighted-only false-green."""
    tested, violations, _ = checks.check_monotonicity_aggregated(rng)
    assert tested > 0 and violations > 0


def test_affine_invariance(rng):
    """Scaling & variable-rescale preserve eta; translation & non-uniform do not (04-affine.md)."""
    inv_scale, inv_var, inv_uni = checks.check_affine(rng)
    assert inv_scale < 1e-9 and inv_var < 1e-9 and inv_uni < 1e-9


def test_continuity_and_boundary(rng):
    """eta continuous on beta>0; L<0 boundary -> 1; degenerate collapse -> 3/4 (05-continuity.md)."""
    jump, eta_fixed, eta_prop = checks.check_continuity(rng)
    assert jump < 1e-1 and eta_fixed > 0.999 and abs(eta_prop - 0.75) < 1e-9


def test_aggregated_cdf(rng):
    """Aggregated closed form equals 1 - E[S]/B on m>=2 instances (07-aggregated.md)."""
    assert checks.check_aggregated(rng, trials=12, N=120_000, tol=6e-3) < 6e-3


def test_mc_consistency(rng):
    """Sampling estimator converges to the closed-form aggregated eta (08-mc-consistency.md)."""
    eta_cf, errs = checks.check_mc_consistency(rng)
    assert errs[-1] < 2e-2 and errs[-1] <= errs[0] + 1e-9


def test_aggregated_linear_identity(rng):
    """The O(m) aggregated path equals the exponential F_S path exactly and the MC 1-E[S]/B
    on random m in {2..6} instances (07-aggregated.md O(m) corollary; referee Q4)."""
    err_fs, err_mc = checks.check_aggregated_linear(rng, trials_per_m=2, n_mc=60_000, tol_mc=1e-2)
    assert err_fs < 1e-9 and err_mc < 1e-2


def test_truncated_mean(rng):
    """expected_violation_per_constraint == beta_j(1-eta_j) algebraically and matches the MC
    mean(max(Z_j,0)) (per-constraint MVI, 02-recovery.md)."""
    err_alg, err_mc = checks.check_truncated_mean(rng, trials=10, N=60_000, tol_mc=1e-2)
    assert err_alg < 1e-12 and err_mc < 1e-2


def test_violation_probability(rng):
    """p_violation_per_constraint == 1 - F_j(0) (pi_at_zero) and matches the MC violation
    fraction."""
    err_exact, err_mc = checks.check_violation_probability(rng, trials=10, N=60_000, tol_mc=1e-2)
    assert err_exact < 1e-12 and err_mc < 1e-2


def test_mu_zero_constancy(rng):
    """mu_j = 0 boundary of Proposition 3: eta constant under centered width scaling
    (03-monotonicity.md edge case)."""
    assert checks.check_mu_zero_constancy(rng, trials=15) < 1e-9


def test_farmer_regression():
    """Pins the interval-model farmer values and the manuscript's K=3 sugarcane variant
    (eta_3 ~ 0.763, P(Z_3>0) ~ 0.76 — the referee's verification numbers)."""
    eta_w, eta_agg, eta3, p3 = checks.check_farmer_regression()
    assert abs(eta_w - 0.6944444444444444) < 1e-9
    assert abs(eta_agg - 0.7209302325581395) < 1e-9
    assert abs(eta3 - 0.763) < 5e-3 and abs(p3 - 0.76) < 5e-3


def test_infeasible_x(rng):
    """Boundedness + MVI + scale invariance hold on nominally-infeasible x, including the
    infeasible microgrid plans (referee Minor 4 extend-branch)."""
    tested, mg_names, err_alg, err_scale, err_mc = checks.check_infeasible_x(
        rng, attempts=60, n_mc=4, N=60_000, tol_mc=1.5e-2)
    assert tested > 0 and len(mg_names) >= 1
    assert err_alg < 1e-12 and err_scale < 1e-9 and err_mc < 1.5e-2


def test_complexity_counts():
    """powerset_indices(K) and GeneralizedUniformSum enumerate exactly 2^K terms for K=1..4
    (Theta(2^K) anchor for 09-complexity.md)."""
    assert checks.check_complexity_counts() == 4


def test_gluing_superlevel(rng):
    """thm:opt-quasiconcave (secao de otimizacao): colagem atraves de ghat = 0 —
    segmentos forte<->exposto permanecem no supernivel {eta >= tau} (E10-S41)."""
    assert checks.check_gluing(rng, trials=12) == 12


def test_criticality_gradient_identity(rng):
    """thm:opt-ratio (proof sketch), identidade exibida
    nabla(phi/ghat) = (nabla phi - (1-eta) abar)/ghat no slab exposto (E10-S41).
    O check KKT no otimo e o bloco T5 de eta_opt (tests/test_eta_opt)."""
    done, worst = checks.check_criticality_gradient_identity(rng, trials=10)
    assert done == 10 and worst < 2e-4
