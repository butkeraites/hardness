"""CI guard for the worked application case studies (Track 1, revised R1).

Asserts the load-bearing claims of the redesigned microgrid-sizing case study
(iso-cost frontier primary + legacy cost-graded panel; referee Major 7/8) so the
numbers the paper cites cannot silently drift:
  - the exact closed-form (aggregated) η matches the sampling estimator on both panels,
  - FRONTIER (identical capital cost by construction): cost is non-ranking, η_weighted's
    top pick is the realized-safest plan, worst-case brittleness picks a different mix,
    and η_weighted tracks realized robustness better than brittleness,
  - LEGACY: the referee's confound is printed verbatim (spend-as-proxy Spearman = 1.00)
    and NVDIC degenerates to 0 on every feasible plan,
  - the frontier still exhibits the η-vs-worst-case reversal: the realized-safest plan
    has a LARGER β than brittleness's pick, and η prefers it anyway.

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
    for panel in ("frontier", "legacy"):
        for name, r in res[panel]["plans"].items():
            assert abs(r["eta_aggregated"] - r["eta_sampling"]) < 0.01, (panel, name)


def test_frontier_cost_nonranking_and_eta_tracks_realized(res):
    h = res["frontier"]["headline"]
    # Identical capital cost by construction => cost cannot rank the frontier.
    assert h["cost_constant"] is True
    assert h["spearman_vs_realized"]["cost_spend_proxy"] is None
    # The primary engine's top pick is the realized-safest plan; brittleness's is not.
    assert h["eta_best"] == h["realized_best"]
    assert h["brittleness_best"] != h["realized_best"]
    # eta_weighted tracks realized robustness strictly better than brittleness.
    assert h["spearman_vs_realized"]["eta_weighted"] > h["spearman_vs_realized"]["brittleness"]


def test_frontier_eta_reverses_worst_case(res):
    plans = res["frontier"]["plans"]
    h = res["frontier"]["headline"]
    safest, brit_pick = h["realized_best"], h["brittleness_best"]
    assert safest != brit_pick
    # eta prefers the realized-safest plan even though it has the LARGER worst case.
    assert plans[safest]["eta_weighted"] > plans[brit_pick]["eta_weighted"]
    assert plans[safest]["brittleness"] > plans[brit_pick]["brittleness"]
    assert (plans[safest]["realized_expected_shortfall"]
            < plans[brit_pick]["realized_expected_shortfall"])


def test_legacy_confound_printed_and_nvdic_degenerate(res):
    h = res["legacy"]["headline"]
    # The referee's Major-7 number, reproduced verbatim: rank-by-spend ties the oracle.
    assert h["spearman_vs_realized"]["cost_spend_proxy"] == pytest.approx(1.0)
    assert h["nvdic_all_zero_feasible"] is True
    for name, r in res["legacy"]["plans"].items():
        if r["feasibility"] >= 1:
            assert r["nvdic"] == 0.0, name


def test_p_violation_co_reported(res):
    """Major 8: every plan row carries (eta, P(violation)) jointly, and the
    closed-form any-violation probability tracks the MC realized rate."""
    for panel in ("frontier", "legacy"):
        for name, r in res[panel]["plans"].items():
            assert 0.0 <= r["p_violation_any_independent"] <= 1.0, (panel, name)
            assert abs(r["p_violation_any_independent"]
                       - r["realized_violation_rate"]) < 0.02, (panel, name)
            assert len(r["p_violation_per_constraint"]) == 2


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
