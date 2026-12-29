"""Um plano que atende a todos os cenarios com folga (pior caso < 0, nota 1) tem de ser aceito
pela meta eta_j >= tau, em cada linha e em todo programa que a usa.

A forma ingenua E[Z^+] <= (1-tau) ghat, sem a parte positiva, exige ghat >= 0 e o elimina; o
teste confere tambem que ela falha, para garantir que os planos usados detectam o erro.
"""
import numpy as np
import pytest

pytest.importorskip("scipy")

from experiments import case_microgrid as mg
from experiments import eta_opt as eo
from hardness_fechado import LPIntervalConstraint, OPUUHardness

TAUS = (0.0, 0.5, 0.9, 0.99, 0.999, 1.0)
ZERO_OK = LPIntervalConstraint(np.array([1.0, -0.5]), np.array([2.0, 0.5]), 3.0, 4.0)
ZERO = np.zeros(2)
FARMER_SAFE = np.array([150.0, 0.0, 120.0, 0.0, 400.0])      # folga nas tres linhas


def _farmer_rows():
    return [(c, FARMER_SAFE) for c in eo.CONS] + [(ZERO_OK, ZERO)]


@pytest.mark.parametrize("tau", TAUS)
def test_eta_opt_rows_accept_plans_that_never_fail(tau):
    for c, x in _farmer_rows():
        assert eo.ghat(c, x) < 0
        assert eo.eta_phi(c, x) == (1.0, 0.0)
        assert eo.rc_slack(c, x, tau) >= 0
        assert eo.rc_slack(c, x, tau, eo.phi_kappa(c, x, eo.DR_KAPPA)) >= 0
        if tau < 1:                                           # a forma ingenua rejeita
            assert (1 - tau) * eo.ghat(c, x) - eo.eta_phi(c, x)[1] < 0


@pytest.mark.parametrize("tau", TAUS)
def test_microgrid_rows_accept_plans_that_never_fail(tau):
    from experiments.check_microgrid_prices import slack
    z = np.array([100.0, 100.0])
    for j, c in enumerate(mg.microgrid_sizing_problem()["constraints"]):
        assert mg._opt_ghat(c, mg._opt_x4(z)) < 0
        assert mg._opt_slack(c, z, tau) >= 0
        assert slack(j, z[0], z[1], tau) >= 0


def test_scores_give_one_to_plans_that_never_fail():
    for c, x in _farmer_rows():
        for mode in ("weighted", "aggregated", "aggregated_fs"):
            assert OPUUHardness([c], weights=np.ones(1)).hardness(x, mode=mode)["eta"] == 1.0


@pytest.mark.parametrize("tau", (0.5, 0.8, 0.95))
def test_generated_cut_keeps_plans_that_never_fail(tau):
    """Corte E[wZ] <= (1-tau) ghat com w = 1{Z_hat > 0}, tirado de um plano com nota < tau."""
    rng = np.random.default_rng(0)
    c = eo.C1
    A = rng.uniform(c.a_lo, c.a_hi, size=(20_000, 5))
    made = 0
    for wheat in (10.0, 40.0, 70.0, 80.0):
        xhat = np.array([wheat, 0.0, 0.0, 0.0, 0.0])
        if eo.eta_phi(c, xhat)[0] >= tau:
            continue
        w = A @ xhat - c.b_lo > 0
        made += 1
        for safe in (FARMER_SAFE, np.array([0.0, 500.0, 0.0, 0.0, 0.0])):
            assert float((w * (A @ safe - c.b_lo)).mean()) <= (1 - tau) * eo.ghat(c, safe)
    assert made
