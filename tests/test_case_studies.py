"""CI guard for the worked application case studies (Track 1).

Asserts the load-bearing claims of the closed-form microgrid-sizing case study so the
numbers the paper cites cannot silently drift:
  - the exact closed-form (aggregated) η matches the sampling estimator,
  - η's ranking of the plans matches the realized Monte-Carlo robustness exactly, while
    worst-case brittleness does not (it inverts the top),
  - the sharpest reversal: the realized-safest plan has a *larger* worst-case β yet a
    *smaller* realized shortfall, and η prefers it, and
  - NVDIC cannot rank any of the feasible plans (all get 0 violation degree).

Uses a smaller scenario count than the committed run for speed; the qualitative claims
hold well within Monte-Carlo error at this size.
"""

from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("scipy")  # case_microgrid uses scipy.stats

from experiments.case_microgrid import run
from hardness_fechado import microgrid_sizing_problem

_VENDORED = Path(__file__).resolve().parents[1] / "experiments" / "data" / "cvrp_smoke.json"


@pytest.fixture(scope="module")
def res():
    # ~20k scenarios keeps the test fast while preserving every qualitative claim.
    return run(xcheck_scenarios=20_000, eval_scenarios=20_000)


def test_closed_form_matches_sampling(res):
    assert res["closed_form_vs_sampling_max_abs_delta"] < 0.01
    for name, r in res["plans"].items():
        assert abs(r["eta_aggregated"] - r["eta_sampling"]) < 0.01, name


def test_eta_ranking_matches_realized_robustness(res):
    h = res["headline"]
    # eta's top pick is the realized-safest plan; brittleness's is not.
    assert h["eta_matches_realized"] is True
    assert h["brittleness_mismatches_realized"] is True
    # eta tracks realized robustness perfectly; brittleness is strictly worse.
    assert h["spearman_eta_vs_realized"] >= 0.99
    assert h["spearman_brittleness_vs_realized"] < h["spearman_eta_vs_realized"]


def test_eta_reverses_worst_case(res):
    rv = res["headline"]["reversal"]
    assert rv["realized_best"] != rv["brittleness_best"]
    # eta prefers the realized-safest plan ...
    assert rv["eta_realized_best"] > rv["eta_brittleness_best"]
    # ... even though that plan has the LARGER worst-case beta ...
    assert rv["brittleness_realized_best"] > rv["brittleness_brittleness_best"]
    # ... and realized robustness confirms eta was right.
    assert rv["shortfall_realized_best"] < rv["shortfall_brittleness_best"]


def test_nvdic_cannot_rank_feasible_plans(res):
    assert res["headline"]["nvdic_all_zero_feasible"] is True
    for name, r in res["plans"].items():
        if r["feasibility"] >= 1:
            assert r["nvdic"] == 0.0, name


def test_instance_within_closed_form_envelope():
    inst = microgrid_sizing_problem()
    # m <= 4 constraints; each constraint has <= ~20 uncertain terms (here 2 renewables).
    assert len(inst["constraints"]) <= 4
    for c in inst["constraints"]:
        widths = np.asarray(c.a_hi) - np.asarray(c.a_lo)
        assert int((widths > 0).sum()) <= 20


# ----------------------- Track 2: scaled CVRP validation -----------------------
# Runs on a vendored interval-LP (no sirom / no network); needs PuLP+CBC, which the
# experiment extra installs. The full Augerat run + committed JSON is the paper artifact.

@pytest.mark.skipif(not _VENDORED.exists(), reason="vendored CVRP instance not present")
def test_cvrp_scaled_smoke():
    pytest.importorskip("pulp")  # CVRP candidate generation needs an LP/MILP solver
    from experiments.case_cvrp import candidate_routes, _score_pool, _tau

    import json
    from baselines import Problem
    d = json.loads(_VENDORED.read_text())
    prob = Problem(lb_A=np.array(d["lb_A"]), ub_A=np.array(d["ub_A"]),
                   lb_b=np.array(d["lb_b"]), ub_b=np.array(d["ub_b"]))
    obj = np.array(d["objective"], dtype=float)
    iset = set(d["integer_variables"])

    sols = candidate_routes(prob, obj, iset, seed=0, l_levels=5, r_random=6)
    assert len(sols) >= 6, "too few distinct feasible candidate routes"

    sc = _score_pool(prob, sols)
    # eta varies across candidates (it ranks them) ...
    assert np.ptp(sc["eta"]) > 0.0
    # ... NVDIC is degenerate on this midpoint-feasible pool (cannot rank — the H1/H3 point) ...
    assert np.ptp(sc["nvdic"]) == 0.0
    # ... and eta is non-redundant with worst-case brittleness (orders differently).
    assert np.ptp(sc["brittleness"]) > 0.0
    assert _tau(sc["eta"], sc["brittleness"]) < 0.95
