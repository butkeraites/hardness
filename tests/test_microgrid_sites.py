"""Microrrede com dado publico (experiments/case_microgrid_sites.py): regra e artefato."""
import json
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("scipy")

from experiments import case_microgrid_sites as cms
from experiments.microgrid_data import OUT as DATA, SITES, solar_cf, wind_cf

ARTIFACT = cms.OUT
MAIN = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "main.tex"


def test_capacity_factor_curves():
    assert wind_cf(np.array([0.0, 2.9, 12.0, 24.9, 25.1])).tolist() == [0.0, 0.0, 1.0, 1.0, 0.0]
    assert solar_cf(np.array([0.0]), np.array([10.0]))[0] == 0.0
    assert solar_cf(np.array([1000.0]), np.array([-5.0]))[0] == pytest.approx(0.86)  # celula a 25 C


def test_cheapest_nominal_matches_linear_program():
    from scipy.optimize import linprog
    rng = np.random.default_rng(1)
    for _ in range(50):
        lo = rng.uniform(0.0, 0.4, size=(2, 2))
        cf = np.stack([lo, lo + 0.2], axis=2)
        need, cost = rng.uniform(4, 12, size=2), np.array([1.0, rng.uniform(1.0, 1.6)])
        lp = linprog(cost, A_ub=-cf.mean(axis=2), b_ub=-need, method="highs")
        assert cms.cheapest_nominal(cf, need, cost) == pytest.approx(lp.fun, rel=1e-9)


def test_exact_model_agrees_with_monte_carlo():
    cf = np.array([[[0.1, 0.35], [0.1, 0.4]], [[0.0, 0.08], [0.25, 0.6]]])
    p = cms.make_problem(cf, np.array([14.0, 12.0]), 4.0)
    x = np.array([20.0, 22.0])
    u = np.random.default_rng(0).random((200_000, 2, 2))
    g = np.array([10.0, 8.0]) - (cf[:, :, 0] + u * (cf[:, :, 1] - cf[:, :, 0])) @ x
    rate, mean = cms.exact_model(p, x)
    assert rate == pytest.approx((g > 0).any(axis=1).mean(), abs=5e-3)
    assert mean == pytest.approx(np.maximum(g, 0).sum(axis=1).mean(), abs=1e-2)


@pytest.mark.skipif(not (ARTIFACT.exists() and DATA.exists()), reason="artifact not present")
def test_artifact_regenerates_from_committed_data():
    res = json.loads(ARTIFACT.read_text())
    summary, _ = cms.site_panel(cms.load(), **cms.BASE)
    assert summary["n_used"] == res["sites"]["n_used"] == len(SITES) == 48
    for k in cms.METRICS:
        assert summary["eta_vs_brittleness"][k]["diff"] == pytest.approx(
            res["sites"]["eta_vs_brittleness"][k]["diff"], abs=1e-9)
