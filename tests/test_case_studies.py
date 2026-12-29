"""CI guard for the worked application case studies (Track 1, revised R1).

Asserts the properties the text states about the ILLUSTRATIVE microgrid instance (its numbers
were found by search; the evidence is ``test_microgrid_sites.py``)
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
    """The committed breadth suite (results/case_cvrp_suite.json): NVDIC's center is 0 on every
    route in BOTH regimes (all candidates are nominally feasible), and η's order differs from
    brittleness's throughout. Reads the JSON only (no compute / sirom)."""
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
        # travel time: also degenerate. Non-zero values in earlier versions were solver residue.
        if tt["n_scored"] > 0:
            assert tt["nvdic"]["nonranking_fraction"] == 1.0, f"{tag}: NVDIC ranked under travel time"
            assert tt["brittleness"]["median"] < 0.95, f"{tag}: η redundant w/ brittleness (travel)"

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
    """Travel-time uncertainty multiplies the arc variables, yet NVDIC's center is still 0 on
    every nominally feasible route; only its halfwidth tie-break can order the pool."""
    pytest.importorskip("pulp")
    from experiments.case_cvrp import candidate_routes, _score_pool, _tau

    prob, obj, iset = _load_problem(_VENDORED_TT)
    sols = candidate_routes(prob, obj, iset, seed=0, l_levels=5, r_random=6)
    assert len(sols) >= 6

    sc = _score_pool(prob, sols)
    assert np.ptp(sc["eta"]) > 0.0
    assert np.ptp(sc["nvdic"]) == 0.0              # center: exactly 0, no solver residue
    assert _tau(sc["eta"], sc["nvdic"]) is None
    assert _tau(sc["eta"], sc["nvdic_lex"]) < 0.95
    assert _tau(sc["eta"], sc["brittleness"]) < 0.95


def test_blocked_cvrp_violations_match_the_full_tensor():
    """_pool_violations sorteia em blocos os mesmos cenarios de sample_scenarios."""
    from baselines import Problem
    from experiments.case_cvrp import _pool_violations
    from experiments.sampler import sample_scenarios, violation_tensor
    rng = np.random.default_rng(3)
    lo, blo = rng.uniform(-1, 1, (6, 5)), rng.uniform(1, 3, 6)
    p = Problem(lb_A=lo, ub_A=lo + rng.uniform(0, 1, (6, 5)), lb_b=blo, ub_b=blo + 0.5)
    sols = [rng.uniform(0, 2, 5) for _ in range(4)]
    A, b = sample_scenarios(p, 230, 11)
    got = _pool_violations(p, sols, 230, 11, block=100)
    for s, x in enumerate(sols):
        np.testing.assert_allclose(got[s], violation_tensor(p, x, A, b), atol=1e-12)


_CVRP_JSON = [_SUITE.parent / f for f in ("case_cvrp.json", "case_cvrp_highs.json")]


def test_total_tie_is_not_evidence_of_non_redundancy():
    """Medida que empata tudo nao pode contar como prova de que eta ordena diferente."""
    from experiments.case_cvrp import decide_all, headline
    empate = {"n_rankable": 0, "nonranking_fraction": 1.0, "median": None, "ci_upper": None,
              "p_redundant": None, "sampling_estimator": {"n": 0, "median": None}}
    difere = {"n_rankable": 27, "nonranking_fraction": 0.0, "median": 0.5, "ci_upper": 0.7,
              "p_redundant": 0.0, "sampling_estimator": {"n": 27, "median": 0.5}}
    igual = {**difere, "median": 0.97, "ci_upper": 0.99, "p_redundant": 0.8}
    quase = {**difere, "nonranking_fraction": 0.9, "n_rankable": 3}
    d = decide_all({"nvdic": empate, "brittleness": difere, "rrf": igual, "nvdic_lex": quase})
    assert [d[t]["non_redundant"] for t in ("nvdic", "brittleness", "rrf", "nvdic_lex")] == [
        False, True, False, False]
    assert d["nvdic"]["reason"].startswith("cannot rank")
    assert d["rrf"]["reason"] == "not established"
    assert headline(d) is False


@pytest.mark.parametrize("path", _CVRP_JSON, ids=lambda p: p.stem)
def test_committed_cvrp_decisions_follow_from_the_summaries(path):
    """As decisoes gravadas sao as que a regra atual da sobre os resumos gravados."""
    import json
    from experiments.case_cvrp import decide_all, headline
    for mode, res in json.loads(path.read_text()).items():
        d = decide_all(res["summary_kendall_tau_b_vs_eta"])
        assert res["decisions_non_redundancy"] == d, mode
        assert res["headline_non_redundant_with_brittleness_and_nvdic"] == headline(d), mode
        assert d["nvdic"]["non_redundant"] is False and d["brittleness"]["non_redundant"] is True
