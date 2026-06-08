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

_DATA = Path(__file__).resolve().parents[1] / "experiments" / "data"
_VENDORED = _DATA / "cvrp_smoke.json"                       # demand mode (RHS-additive)
_VENDORED_TT = _DATA / "cvrp_smoke_traveltime.json"        # travel-time mode (A-multiplying)
_SUITE = Path(__file__).resolve().parents[1] / "experiments" / "results" / "case_cvrp_suite.json"


def _load_problem(path):
    import json
    from baselines import Problem
    d = json.loads(path.read_text())
    prob = Problem(lb_A=np.array(d["lb_A"]), ub_A=np.array(d["ub_A"]),
                   lb_b=np.array(d["lb_b"]), ub_b=np.array(d["ub_b"]))
    return prob, np.array(d["objective"], dtype=float), set(d["integer_variables"])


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


@pytest.mark.skipif(not _SUITE.exists(), reason="breadth suite results not present")
def test_cvrp_breadth_pattern_holds_across_families():
    """The committed breadth suite (results/case_cvrp_suite.json) must keep the headline pattern:
    across families, demand-mode NVDIC is degenerate, travel-mode NVDIC can rank, and η is
    non-redundant with brittleness throughout. Reads the JSON only (no compute / sirom)."""
    import json
    suite = json.loads(_SUITE.read_text())["suite"]
    jobs = [j for j in suite if "error" not in j]
    assert jobs, "no successful breadth jobs"

    for j in jobs:
        dm, tt = j["modes"]["demand"], j["modes"]["travel_time"]
        tag = f"{j['slug']}@k{j['k']}"
        # demand: NVDIC degenerate (cannot rank) ...
        if dm["n_scored"] > 0:
            assert dm["nvdic"]["nonranking_fraction"] == 1.0, f"{tag}: NVDIC ranked under demand"
            # ... and η non-redundant with worst-case brittleness.
            if dm["brittleness"]["median"] is not None:
                assert dm["brittleness"]["median"] < 0.95, f"{tag}: η redundant w/ brittleness (demand)"
        # travel-time: where there is a real pool, NVDIC CAN rank yet η stays non-redundant with it.
        if tt["n_scored"] >= 4:
            assert tt["nvdic"]["nonranking_fraction"] < 1.0, f"{tag}: NVDIC degenerate under travel-time"
            assert tt["nvdic"]["median"] < 0.95, f"{tag}: η redundant w/ NVDIC (travel-time)"

    # demand-mode NVDIC degeneracy is universal across the families that produced a pool
    demand_jobs = [j for j in jobs if j["modes"]["demand"]["n_scored"] > 0]
    assert all(j["modes"]["demand"]["nvdic"]["nonranking_fraction"] == 1.0 for j in demand_jobs)
    assert len({j["slug"] for j in demand_jobs}) >= 5, "breadth should span several families"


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
def test_cvrp_demand_mode_smoke():
    """Demand uncertainty is RHS-additive: NVDIC is degenerate (cannot rank), η can."""
    pytest.importorskip("pulp")
    from experiments.case_cvrp import candidate_routes, _score_pool, _tau

    prob, obj, iset = _load_problem(_VENDORED)
    sols = candidate_routes(prob, obj, iset, seed=0, l_levels=5, r_random=6)
    assert len(sols) >= 6, "too few distinct feasible candidate routes"

    sc = _score_pool(prob, sols)
    assert np.ptp(sc["eta"]) > 0.0                 # eta ranks the candidates
    assert np.ptp(sc["nvdic"]) == 0.0              # NVDIC degenerate here (the H1/H3 point)
    assert np.ptp(sc["brittleness"]) > 0.0
    assert _tau(sc["eta"], sc["brittleness"]) < 0.95   # non-redundant with worst case


@pytest.mark.skipif(not _VENDORED_TT.exists(), reason="vendored travel-time CVRP instance not present")
def test_cvrp_travel_time_mode_smoke():
    """Travel-time uncertainty multiplies the arc variables, so NVDIC's center/halfwidth depends on
    the route and CAN rank — yet η is still non-redundant with it (the complement of demand mode)."""
    pytest.importorskip("pulp")
    from experiments.case_cvrp import candidate_routes, _score_pool, _tau

    prob, obj, iset = _load_problem(_VENDORED_TT)
    sols = candidate_routes(prob, obj, iset, seed=0, l_levels=5, r_random=6)
    assert len(sols) >= 6

    sc = _score_pool(prob, sols)
    assert np.ptp(sc["eta"]) > 0.0
    # the contrast with demand mode: here NVDIC is NOT degenerate -- it can rank the routes ...
    assert np.ptp(sc["nvdic"]) > 0.0
    # ... yet eta is non-redundant with both NVDIC (the closest threat) and brittleness.
    assert _tau(sc["eta"], sc["nvdic"]) < 0.95
    assert _tau(sc["eta"], sc["brittleness"]) < 0.95
