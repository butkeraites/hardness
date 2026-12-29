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


def test_nvdic_matches_hand_computed():
    """NVDIC reproduces values hand-derived from Cheng et al. (2017) eq. 4 (E4-S02 AC).

    One constraint a·x <= b, x=[1]: a in [1,3] -> LHS a·x in [1,3], g^c=2, g^w=1.
    """
    # violated, equal widths: b in [0,2] -> b^c=1, b^w=1; g^c=2>b^c=1 (case 3)
    #   NVD^c = (2-1)/(|2|+|1|) = 1/3 ; NVD^w = |1-1|/(1+1) = 0
    p1 = Problem(lb_A=[[1.0]], ub_A=[[3.0]], lb_b=[0.0], ub_b=[2.0])
    r1 = score(p1, [1.0])["nvdic"]
    assert r1["total_nvdic_center"] == pytest.approx(1.0 / 3.0)
    assert r1["total_nvdic_width"] == pytest.approx(0.0)
    # violated, unequal widths: LHS a in [0,4] -> g^c=2, g^w=2; b in [0.5,1.5] -> b^c=1, b^w=0.5
    #   NVD^c=(2-1)/3=1/3 ; NVD^w=|2-0.5|/(2+0.5)=0.6
    p2 = Problem(lb_A=[[0.0]], ub_A=[[4.0]], lb_b=[0.5], ub_b=[1.5])
    r2 = score(p2, [1.0])["nvdic"]
    assert r2["total_nvdic_center"] == pytest.approx(1.0 / 3.0)
    assert r2["total_nvdic_width"] == pytest.approx(0.6)
    # satisfied center (g^c<b^c) -> NVDIC <0,0>
    p3 = Problem(lb_A=[[1.0]], ub_A=[[3.0]], lb_b=[4.0], ub_b=[6.0])  # g^c=2 < b^c=5
    r3 = score(p3, [1.0])["nvdic"]
    assert r3["total_nvdic_center"] == pytest.approx(0.0)
    assert r3["feasible_nvdic"] is True


def test_rrf_radius():
    """RRF = largest uncertainty scale keeping strong feasibility (E4-S03)."""
    # nominal strictly feasible, single constraint: a in [1,1] (no A uncertainty), x=1, b in [3,5]
    #   mu = 1 - 4 = -3 ; H = 0 + 1 = 1 ; RRF = 3 (>1 -> strongly feasible at s=1)
    p = Problem(lb_A=[[1.0]], ub_A=[[1.0]], lb_b=[3.0], ub_b=[5.0])
    assert score(p, [1.0])["rrf"]["radius"] == pytest.approx(3.0)
    # nominal infeasible (midpoint violates) -> RRF = 0
    p2 = Problem(lb_A=[[1.0]], ub_A=[[1.0]], lb_b=[-2.0], ub_b=[0.0])  # mu = 1-(-1)=2 >0
    assert score(p2, [1.0])["rrf"]["radius"] == pytest.approx(0.0)


def test_rrf_is_limited_only_by_rows_the_uncertainty_can_violate():
    """Uma linha justa sem incerteza (a igualdade de fluxo das rotas) nao limita o raio."""
    def radius(rows, b, x=(1.0, 1.0)):
        lo, hi = zip(*rows)
        blo, bhi = zip(*b)
        return score(Problem(lb_A=lo, ub_A=hi, lb_b=blo, ub_b=bhi), x, ["rrf"])["rrf"]["radius"]

    sure = ([1.0, 1.0], [1.0, 1.0])                   # x1 + x2, sem incerteza
    risky = ([0.0, 1.0], [2.0, 1.0])                  # nominal 2, meia largura 1
    assert radius([risky], [(2.5, 2.5)]) == pytest.approx(0.5)
    assert radius([risky, sure], [(2.5, 2.5), (2.0, 2.0)]) == pytest.approx(0.5)      # justa e certa
    assert radius([risky, sure], [(2.5, 2.5), (1.0, 1.0)]) == 0.0                     # certa e violada
    assert radius([risky, sure], [(2.0, 2.0), (9.0, 9.0)]) == 0.0                     # justa e incerta
    assert radius([risky], [(5.0, 5.0)]) == pytest.approx(3.0)       # limita acima de 1, como antes
    assert radius([sure], [(2.0, 2.0)]) == np.inf
    # o campo auxiliar segue o rotulo na tolerancia, mesmo com o raio um triz abaixo de 1
    p = Problem(lb_A=[[0.0]], ub_A=[[2.0]], lb_b=[2.0 - 1e-9], ub_b=[2.0 - 1e-9])
    r = score(p, [1.0], ["rrf", "feasibility"])
    assert r["rrf"]["radius"] < 1.0 and r["feasibility"]["label"] == "strong"
    assert r["rrf"]["strongly_feasible_nominal_box"]
    # residuo do solver nao cria incerteza numa linha justa
    assert radius([risky], [(1.0, 1.0)], x=(1e-12, 1.0)) == np.inf


def test_chance_quantiles():
    """Chance-ε reports the (1-ε)-quantile of the aggregate violation, EXATO (E4-S04 + R4
    Claim 7: a fixture analitica agora e asserida em precisao de bissecao, nao em tolerancia
    Monte-Carlo)."""
    # deterministic strongly-feasible (no uncertainty): a=[1,1], x=1, b=[5,5] -> g=-4 always, S=0
    strong = Problem(lb_A=[[1.0]], ub_A=[[1.0]], lb_b=[5.0], ub_b=[5.0])
    rs = score(strong, [1.0])["chance"]
    assert rs["violation_prob"] == pytest.approx(0.0)
    assert all(rs["chance_feasible"].values())              # all quantiles <= 0
    # partial: a in [0,2], x=1, b=[1,1] -> S=(a-1)^+ , a~U[0,2]; F_S(t)=(1+t)/2 em [0,1]:
    # P(S>0)=0.5 exato, q_{0.95}(S)=0.9 exato
    part = Problem(lb_A=[[0.0]], ub_A=[[2.0]], lb_b=[1.0], ub_b=[1.0])
    rp = score(part, [1.0])["chance"]
    assert rp["method"] == "exact_fs"
    assert rp["violation_prob"] == pytest.approx(0.5, abs=1e-12)
    assert rp["quantiles"]["0.05"] == pytest.approx(0.9, abs=1e-6)   # value (ε=0.05 quantile)


def test_chance_exact_vs_sampled_and_fallback():
    """R4 Claim 7: (i) exato ≈ Monte-Carlo de alta resolucao no farmer; (ii) o fallback
    Bonferroni (>12 restricoes ativas) e um limitante superior do quantil amostrado;
    (iii) chance_sampled permanece registrado como cross-check."""
    import numpy as np
    from baselines._sampling import aggregate_violations

    prob = Problem.from_schema(FARMER)
    exact = score(prob, FARMER_X, ["chance"])["chance"]
    assert exact["method"] == "exact_fs"
    S = aggregate_violations(prob, FARMER_X, n_scenarios=200_000, seed=20260611)
    for eps in (0.01, 0.05, 0.10):
        q_mc = float(np.quantile(S, 1.0 - eps))
        q_ex = exact["quantiles"][str(eps)]
        assert q_ex == pytest.approx(q_mc, rel=0.02), (eps, q_ex, q_mc)

    # fallback: 13 restricoes identicas a~U[0,2], b=1 -> ativa o caminho Bonferroni
    m13 = Problem(lb_A=[[0.0]] * 13, ub_A=[[2.0]] * 13, lb_b=[1.0] * 13, ub_b=[1.0] * 13)
    fb = score(m13, [1.0], ["chance"])["chance"]
    assert fb["method"] == "per_constraint_bonferroni"
    S13 = aggregate_violations(m13, [1.0], n_scenarios=100_000, seed=7)
    assert fb["quantiles"]["0.05"] >= float(np.quantile(S13, 0.95))  # limitante superior

    smp = score(prob, FARMER_X, ["chance_sampled"])["chance_sampled"]
    assert smp["method"] == "sampled"
    assert smp["value"] == pytest.approx(exact["value"], rel=0.05)


def test_bw_robustness():
    """bw-robustness: floor-gated count of target-meeting scenarios (Roy 2010 / Gabrel 2013)."""
    # strongly feasible -> all scenarios feasible, floor met -> bw = 1.0
    strong = Problem(lb_A=[[1.0]], ub_A=[[1.0]], lb_b=[5.0], ub_b=[5.0])
    assert score(strong, [1.0])["bw"]["value"] == pytest.approx(1.0)
    # always violates by the full worst case: a=[1,1] x=1 b=[-5,-5] -> S=6 always, B=6,
    #   worst=6 > 0.8*B=4.8 -> floor violated -> bw = 0
    bad = Problem(lb_A=[[1.0]], ub_A=[[1.0]], lb_b=[-5.0], ub_b=[-5.0])
    rb = score(bad, [1.0])["bw"]
    assert rb["brittleness_B"] == pytest.approx(6.0)
    assert rb["value"] == pytest.approx(0.0)


def test_all_six_baselines_registered():
    """The full E4 baseline set plus the hardness engines are registered (E4-S05)."""
    expected = {"brittleness", "feasibility", "nvdic", "rrf", "chance", "bw",
                "hardness_weighted", "hardness_aggregated"}
    assert expected <= set(REGISTRY)


def test_from_schema_accepts_extra_keys():
    """from_schema ignores service/sirom-only keys (solutions, options, objective)."""
    payload = dict(FARMER, solutions=[{"x": FARMER_X}], options={"engine": "closed_form"},
                   objective=[1, 0, 1, 0, 1])
    prob = Problem.from_schema(payload)
    assert prob.m == 3 and prob.n == 5


def test_gamma_protection_farmer_and_basic():
    """Gamma-protection (R1): nominal-infeasible -> 0; strong feasibility -> +inf;
    fractional crossing interpolated exactly."""
    prob = Problem.from_schema(FARMER)
    g = score(prob, FARMER_X, ["gamma"])["gamma"]
    # farmer constraint 2 is nominally violated (mu_2 = +60) -> protection budget 0
    assert g["value"] == pytest.approx(0.0)

    # single constraint v*x <= b, v in [1,3], x=1, b=4: mu = 2-4 = -2, dev = 1
    # -> absorbs every deviation: no row can be violated, so nothing limits the budget
    strong = Problem(lb_A=[[1.0]], ub_A=[[3.0]], lb_b=[4.0], ub_b=[4.0])
    assert score(strong, [1.0], ["gamma"])["gamma"]["value"] == np.inf

    # same but b=2.5: mu = -0.5, dev = 1 -> fractional gamma = 0.5
    frac = Problem(lb_A=[[1.0]], ub_A=[[3.0]], lb_b=[2.5], ub_b=[2.5])
    assert score(frac, [1.0], ["gamma"])["gamma"]["value"] == pytest.approx(0.5)


def test_gamma_is_limited_only_by_rows_the_uncertainty_can_violate():
    """Emenda de 2026-12-28 do plano. Contas a mao, x = (1, 1), v11 e v12 em [1, 3] (meia largura 1)."""
    def gamma(rows, b, x=(1.0, 1.0)):
        lb, ub = zip(*rows)
        return score(Problem(lb_A=lb, ub_A=ub, lb_b=b, ub_b=b), x, ["gamma"])["gamma"]["value"]

    risky = ([1.0, 1.0], [3.0, 3.0])            # nominal 4; b = 5,5: folga 1,5 -> 1 termo + 0,5 do outro
    assert gamma([risky], [5.5]) == pytest.approx(1.5)
    # linha sem termo incerto, cumprida (folgada ou justa): nao limita. O codigo antigo dava 0.
    sure = ([1.0, 1.0], [1.0, 1.0])
    assert gamma([risky, sure], [5.5, 9.0]) == pytest.approx(1.5)
    assert gamma([risky, sure], [5.5, 2.0]) == pytest.approx(1.5)
    # linha que absorve o seu unico desvio (nominal 2, desvio 1, b = 9): o codigo antigo dava 1.
    absorbs = ([1.0, 0.0], [3.0, 0.0])
    assert gamma([risky, absorbs], [5.5, 9.0]) == pytest.approx(1.5)
    # nominalmente violada, mesmo sem incerteza: 0
    assert gamma([risky, sure], [5.5, 1.0]) == 0.0
    # nada limita: infinito, com e sem incerteza ativa
    assert gamma([sure], [9.0]) == np.inf
    assert gamma([risky, absorbs], [9.0, 9.0]) == np.inf
    # residuo do solver em x nao cria termo incerto
    assert gamma([risky, absorbs], [3.5, 9.0], x=(1.0, 1e-12)) == np.inf
    assert gamma([risky], [2.5], x=(1.0, 1e-12)) == pytest.approx(0.5)
