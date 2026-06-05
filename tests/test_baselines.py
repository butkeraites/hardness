"""Tests for the E4 baseline scorers and the unified interface.

Covers: the conformance contract every scorer must satisfy (E4-S05), the brittleness
values reproduced from the hand-computed farmer instance (E4-S01), the weak/strong
feasibility classification, and agreement of the hardness wrapper with the closed-form
golden values.
"""
import numpy as np
import pytest

from baselines import Problem, REGISTRY, Scorer, score

# The farmer instance in the shared (sirom / hardness_service) schema, A·x <= b form.
FARMER = {
    "lb_A": [[-3.0, -1.0, 0.0, 0.0, 0.0],
             [0.0, 0.0, -3.6, -1.0, 0.0],
             [0.0, 0.0, 0.0, 0.0, -24.0]],
    "ub_A": [[-2.0, -1.0, 0.0, 0.0, 0.0],
             [0.0, 0.0, -2.4, -1.0, 0.0],
             [0.0, 0.0, 0.0, 0.0, -16.0]],
    "lb_b": [-200.0, -240.0, -6000.0],
    "ub_b": [-200.0, -240.0, -6000.0],
    "integer_variables": [0, 1, 2, 3, 4],
}
FARMER_X = [100.0, 0.0, 50.0, 30.0, 300.0]


@pytest.fixture
def farmer():
    return Problem.from_schema(FARMER)


def test_conformance_all_scorers(farmer):
    """Every registered scorer satisfies the interface: returns a dict with a numeric
    'value', a bool direction, and a self-identifying name (E4-S05)."""
    assert REGISTRY, "no scorers registered"
    results = score(farmer, FARMER_X)
    assert set(results) == set(REGISTRY)
    for name, sc in REGISTRY.items():
        assert isinstance(sc, Scorer)
        assert isinstance(sc.higher_is_better, bool)
        r = results[name]
        assert isinstance(r["value"], (int, float)) and np.isfinite(r["value"])
        assert r["scorer"] == name
        assert r["higher_is_better"] == sc.higher_is_better


def test_brittleness_farmer_golden(farmer):
    """β reproduces the hand-computed farmer values (E4-S01 AC)."""
    r = score(farmer, FARMER_X)["brittleness"]
    assert r["beta_per_constraint"] == pytest.approx([0.0, 90.0, 1200.0])
    assert r["beta_aggregate"] == pytest.approx(1290.0)
    assert r["beta_max"] == pytest.approx(1200.0)
    assert r["value"] == pytest.approx(1290.0)  # lower is more robust


def test_feasibility_labels():
    """strong / weak / infeasible classification on hand-built fixtures."""
    # strong: worst case still satisfied
    strong = Problem(lb_A=[[1.0]], ub_A=[[2.0]], lb_b=[10.0], ub_b=[10.0])
    assert score(strong, [3.0])["feasibility"]["label"] == "strong"  # sup_g = 6-10 = -4
    # weak: best case satisfied, worst case violated
    weak = Problem(lb_A=[[1.0]], ub_A=[[2.0]], lb_b=[5.0], ub_b=[5.0])
    assert score(weak, [3.0])["feasibility"]["label"] == "weak"      # inf=-2, sup=+1
    # infeasible: violated even in the best case
    infeasible = Problem(lb_A=[[1.0]], ub_A=[[2.0]], lb_b=[2.0], ub_b=[2.0])
    assert score(infeasible, [3.0])["feasibility"]["label"] == "infeasible"  # inf=+1


def test_feasibility_farmer_is_corn_infeasible(farmer):
    """The farmer candidate violates the corn constraint even at best-case yield
    (3.6*50 + 30 = 210 < 240), so it is not even weakly feasible."""
    r = score(farmer, FARMER_X)["feasibility"]
    assert r["label"] == "infeasible"
    assert r["max_inf_violation"] == pytest.approx(30.0)  # corn: 210 short of 240 -> +30


def test_hardness_wrapper_matches_closed_form(farmer):
    """The hardness scorers reproduce the closed-form golden η (consistency with the
    core engine and with experiments/repro_check.py)."""
    res = score(farmer, FARMER_X)
    assert res["hardness_weighted"]["value"] == pytest.approx(0.6944444444444444)
    assert res["hardness_aggregated"]["value"] == pytest.approx(0.7209302325581395)


def test_from_schema_accepts_extra_keys():
    """from_schema ignores service/sirom-only keys (solutions, options, objective)."""
    payload = dict(FARMER, solutions=[{"x": FARMER_X}], options={"engine": "closed_form"},
                   objective=[1, 0, 1, 0, 1])
    prob = Problem.from_schema(payload)
    assert prob.m == 3 and prob.n == 5
