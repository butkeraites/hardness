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


def test_width_monotonicity_sign(rng):
    """sign(d eta / d width) = -sign(nominal violation) on every instance (03-monotonicity.md)."""
    n_ok, n_total = checks.check_monotonicity(rng)
    assert n_ok == n_total
