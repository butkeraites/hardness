"""Numeros escritos na prosa do artigo, conferidos contra os artefatos gravados.

As tabelas ja saem dos JSON (`make_tables.py --check`); aqui ficam as frases que citam numeros
ou afirmam algo sobre eles. Cada teste exige que a frase esteja no .tex, menos
`test_width_law_per_row`, que so confere uma formula. O que sustenta a frase varia:
- refeito dos candidatos gravados: decisoes da H1, decisoes dos conjuntos mistos em 0,95, taxas de
  inversao e igualdade do Gamma entre os dois solvers;
- refeito dos resumos gravados: decisoes dos mistos nos outros limiares e as do CVRP com tolerancia;
- lido do JSON: os demais numeros, inclusive a decisao do CVRP sem tolerancia;
- conferido por formula, sem resultado gravado: desvio da normal truncada e lei da largura;
- com cenarios sorteados aqui, por semente fixa: com que frequencia os planos binarios falham.
Nao roda solver. Cobre as frases listadas aqui, nao todos os numeros do artigo.

Run: python -m pytest tests/test_prose_numbers.py -q
"""

import json
import math
import re
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("scipy")
pytest.importorskip("pulp")

from baselines import Problem, score
from baselines.gamma_protection import gamma_protection
from experiments import _stats
from experiments.h4_head_to_head import redundancy_decisions
from experiments.sampler import sample_scenarios
from experiments.h1_divergence import MIN_CANDIDATES, TARGETS, cell_of, grid_pools, run_h1

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "docs" / "Study_of_hardness"


def _tex(rel):
    return re.sub(r"\s+", " ", (PAPER / rel).read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def h1():
    """H1 refeito dos candidatos gravados, sem tolerancia, com a menor e com a do estudo. O bootstrap
    (so os ICs, que nao decidem) usa poucas replicas."""
    mp = pytest.MonkeyPatch()
    mp.setenv("HARDNESS_POOLS_ONLY", "1")
    mp.delenv("HARDNESS_SOLVER", raising=False)
    mp.setattr("experiments.h1_divergence.N_BOOT", 50)
    try:
        yield {tol: run_h1(gt_subset=0, tol=tol) for tol in (0.0, 1e-12, 1e-6)}
    finally:
        mp.undo()


def _mixed_pools():
    for r in grid_pools((0.05, 0.10, 0.20, 0.30), 30, 5, 4, 20260605, infeasible=True):
        xs = r["feasible"] + r["infeasible"]
        if len(xs) >= MIN_CANDIDATES:
            yield Problem.from_schema(r["problem"]), np.array(xs, dtype=float), cell_of(r["meta"])


MAIN = _tex("main.tex")
OPT = _tex("sections/optimization_over_hardness.tex")


def _json(name):
    return json.loads((ROOT / "experiments" / "results" / f"{name}.json").read_text(encoding="utf-8"))


def diz(*frases, tex=MAIN):
    for frase in frases:
        assert re.sub(r"\s+", " ", frase) in tex, f"frase ausente do artigo: {frase!r}"


def test_microgrid_prices():
    diz(r"differ from the unrounded summer price by less than $0.05\%$",
        r"The winter constraint is slack at every $\tau$ shown",
        r"the stored price is below $10^{-4}$ (solver residue, at $\tau=0.99$)",
        r"accepts up to $0.5\%$ or $0.05$ in absolute value")
    d = _json("check_microgrid_prices")
    assert (d["config"]["rel_tol"], d["config"]["abs_tol"]) == (0.005, 0.05)
    for t in d["by_tau"]:
        summer, winter = t["published"]
        assert max(abs(v / summer - 1) for v in t["left_right_per_row"][0]["1e-05"]) < 5e-4
        assert t["active_rows"] == [0]
        assert t["left_right_per_row"][1]["1e-05"] == [0, 0]
        assert 0 <= winter < 1e-4 and (winter == 0 or t["tau"] == 0.99)


def _flat(x, pre=""):
    if isinstance(x, dict):
        for k, v in x.items():
            yield from _flat(v, f"{pre}/{k}")
    elif isinstance(x, list):
        for i, v in enumerate(x):
            yield from _flat(v, f"{pre}/{i}")
    else:
        yield pre, x


def _changed(block, a, b):
    da, db = (dict(_flat(block["by_tolerance"][t]["decisions"])) for t in (a, b))
    assert da.keys() == db.keys()
    return {k for k in da if da[k] != db[k]}


def _max_shift(block, tols):
    meds = [block["by_tolerance"][t]["medians"] for t in tols]
    out = 0.0
    for k in meds[0]:
        vals = [m[k] for m in meds]
        assert len({v is None for v in vals}) == 1, k
        if vals[0] is not None:
            out = max(out, max(vals) - min(vals))
    return out


def test_tolerance_prose(h1):
    diz(r"On the design-grid pools the residue never exceeds $4\times10^{-13}$",
        r"smallest real slack is $4\times10^{-5}$", r"no median moves by more than $0.005$",
        r"From $10^{-12}$ to $10^{-4}$ no decision changes and no median moves by more than $0.007$, except the "
        r"radius's on the routes (up to $0.018$)",
        r"order $70\%$ of the grid pools and $96\%$ of the travel-time pools",
        r"realized rate falls from $0.69$ to $0.55$",
        r"from $0.831$ to $0.845$ on the grid, from $0.446$ to $0.585$ on the travel-time routes, "
        r"and from $0.505$ to $0.522$ on the demand routes",
        r"goes from $0.45$ to $0.53$ on the grid", r"falls from $81\%$ to $15\%$",
        r"\emph{Decisions}: two change, both on the routing pools",
        r"The H1 decisions are the same at every tolerance")
    d = _json("tolerance_sensitivity")
    assert max(v["largest_within_tol"] for v in d["residue"].values()) < 4e-13
    assert 4e-5 < min(v["smallest_real_slack"] for v in d["residue"].values()) < 5e-5
    assert all(k.startswith("grid_") for k in d["residue"])       # so a grade foi medida

    tols = sorted(d["h1"]["by_tolerance"], key=float)
    com = [t for t in tols if float(t) >= 0.99e-12]
    perto = [t for t in tols if 0.99e-7 <= float(t) <= 1.01e-5]
    assert len(perto) == 3 and len(com) == len(tols) - 1
    blocos = [d["h1"], d["h4"], d["cvrp"]]
    for b in blocos:
        assert all(not _changed(b, com[0], t) for t in com)
    assert max(_max_shift(b, perto) for b in blocos) <= 0.005
    raio = {}                                     # a excecao dita no texto; sai antes do limite geral
    for t in tols:
        for regime in ("demand", "travel_time"):
            v = d["cvrp"]["by_tolerance"][t]["medians"].pop(f"{regime}|rrf")
            if t in com:
                raio.setdefault(regime, []).append(v)
    assert round(max(max(v) - min(v) for v in raio.values()), 3) == 0.018
    assert max(_max_shift(b, com) for b in blocos) <= 0.007

    zero = [b["by_tolerance"]["0"] for b in blocos]
    um = [b["by_tolerance"][com[0]] for b in blocos]
    r = lambda x, n: round(x, n)
    assert (1 - zero[0]["other"]["nvdic"]["nonranking"]) == pytest.approx(0.70, abs=.005)
    assert 1 - zero[2]["other"]["travel_time|nvdic"] == pytest.approx(0.96, abs=.005)
    assert um[0]["other"]["nvdic"]["nonranking"] == um[2]["other"]["travel_time|nvdic"] == 1
    k = "nvdic|violation_rate"
    assert (r(zero[1]["medians"][k], 2), r(um[1]["medians"][k], 2)) == (0.69, 0.55)
    par = lambda i, k, n: (r(zero[i]["medians"][k], n), r(um[i]["medians"][k], n))
    assert par(0, "brittleness", 3) == (0.831, 0.845)
    assert par(2, "travel_time|brittleness", 3) == (0.446, 0.585)
    assert par(2, "demand|brittleness", 3) == (0.505, 0.522)
    assert par(0, "feasibility", 2) == (0.45, 0.53)
    f = "demand|feasibility"
    assert (r(zero[2]["other"][f], 2), r(um[2]["other"][f], 2)) == (0.81, 0.15)
    # H1: refeito dos candidatos em tres tolerancias; as gravadas tem de concordar em todas
    for tol, r in h1.items():
        assert {t for t, v in r["decisions"].items() if v["non_redundant"]} == {"rrf"}, tol
    for t in tols:
        assert d["h1"]["by_tolerance"][t]["decisions"] == {t_: t_ == "rrf" for t_ in TARGETS}
    assert _changed(d["h4"], "0", com[0]) == set()
    assert _changed(d["cvrp"], "0", com[0]) == {"/travel_time|nvdic", "/demand|feasibility"}
    # CVRP: quem empata metade dos conjuntos ou mais nao pode ser decidido; a decisao na tolerancia do
    # estudo sai dos resumos. So "NVDIC sem tolerancia" fica como gravada (refaze-la pede o SIROM).
    assert zero[2]["other"][f] >= 0.5 and not zero[2]["decisions"][f]
    assert um[2]["other"]["travel_time|nvdic"] >= 0.5 and not um[2]["decisions"]["travel_time|nvdic"]
    from experiments.case_cvrp import decide_all
    cv = _json("case_cvrp")
    for regime in ("demand", "travel_time"):
        novo = decide_all(cv[regime]["summary_kendall_tau_b_vs_eta"])
        gravado = d["cvrp"]["by_tolerance"]["1e-06"]["decisions"]
        assert {f"{regime}|{m}": v["non_redundant"] for m, v in novo.items()} == {
            k_: v for k_, v in gravado.items() if k_.startswith(regime + "|")}


def test_h1_decision(h1):
    """A afirmacao central: so o raio. Refeita dos candidatos, e dita nos quatro lugares do artigo."""
    diz(r"In the planned divergence test, though, redundancy is rejected only against the radius of robust feasibility, "
        r"not against the worst case, whose best solutions hardness shares on every pool of that test",
        r"The planned divergence test rejects redundancy only against the radius of robust feasibility, not against the worst case",
        r"The planned test rejects redundancy only against the radius of robust feasibility",
        r"where the planned test rejects redundancy only against the radius of robust feasibility and not against the worst case",
        r"\emph{Redundancy is rejected only against the radius of robust feasibility}, at all three thresholds",
        r"below $0.95$ in all $8$ cells ($p=0.004$)", r"below $0.95$ in $4$ of the $8$ cells ($p=0.64$)",
        r"(cell medians $0.74$--$0.88$)", r"(smallest possible $p=0.0625$)",
        r"the best solution differs in $13.3\%$ of the pools",
        r"its first half alone would hold against bw-robustness, the radius, and the feasibility label")
    r = h1[1e-6]
    dec = r["decisions"]
    assert not dec["nvdic"]["evaluable"]
    for t in ("brittleness", "chance", "bw", "feasibility"):
        assert (dec[t]["n_cells_below"], dec[t]["n_cells"]) == (4, 8)
        assert round(dec[t]["sign_test_p"], 2) == 0.64 and not any(dec[t]["non_redundant_by_tau0"].values())
    assert (dec["rrf"]["n_cells_below"], round(dec["rrf"]["sign_test_p"], 3)) == (8, 0.004)
    assert all(dec["rrf"]["non_redundant_by_tau0"].values())
    assert all(r["summary"][t]["top1_disagreement_rate"] == 0 for t in TARGETS)
    weak = r["exploratory_without_strongly_feasible"]
    assert weak["n_scored"] == 120
    b = weak["decisions"]["brittleness"]
    assert (b["n_cells_below"], b["n_cells"], b["sign_test_p"]) == (4, 4, 0.0625)
    assert not any(v["non_redundant"] for v in weak["decisions"].values())
    assert round(weak["summary"]["brittleness"]["kendall_tau_b"]["median"], 3) == 0.750
    assert round(weak["summary"]["brittleness"]["top1_disagreement_rate"], 3) == 0.133
    # o arquivo gravado diz o mesmo que o recalculo, com CBC e com HiGHS
    for nome in ("h1_divergence", "h1_divergence_highs"):
        g = _json(nome)
        assert {t for t, v in g["decisions"].items() if v["non_redundant"]} == {"rrf"}
        assert all(x["non_redundant"] == ["rrf"] and x["brittleness_top1_disagreement"] == 0
                   for x in g["sensitivity_eta_vs_brittleness"])
    antes = {t: v["earlier_criterion"] for t, v in _json("h1_divergence")["decisions"].items()}
    assert {t for t, v in antes.items() if v["condition_a_tau"]} == {"bw", "rrf", "feasibility"}
    assert not any(v["supported"] or v["condition_b_top1"] for v in antes.values())


def test_reversals_and_mixed_decisions():
    """112/169 e 60 %, contados aqui pela definicao do plano; e as decisoes dos conjuntos mistos."""
    diz(r"$66\%$ of the feasible pools of Table~\ref{tab:h1} ($112$ of $169$)", r"$60\%$ of mixed-pool instances")

    def conta(pools, **medidas):
        n = rev = 0
        tau = {m: [] for m in medidas}
        for p, xs, cell in pools:
            r = [score(p, x, ["hardness_weighted", "brittleness", *medidas]) for x in xs]
            eta = np.array([v["hardness_weighted"]["value"] for v in r])
            beta = np.array([v["brittleness"]["value"] for v in r])
            db = beta[:, None] - beta[None, :]        # > 0: a coluna e melhor para brittleness
            de = eta[:, None] - eta[None, :]          # > 0: a linha e melhor para eta
            n += 1
            rev += bool(np.any((db > 0.01 * np.ptp(beta)) & (de > 0.01)))
            for m, sinal in medidas.items():
                t = _stats.tau_b(eta, sinal * np.array([v[m]["value"] for v in r]))
                if t is not None:
                    tau[m].append((t, cell))
        return n, rev, tau

    feasible = ((Problem.from_schema(r["problem"]), np.array(r["feasible"]), cell_of(r["meta"]))
                for r in grid_pools((0.05, 0.20), 30, 5, 4, 20260605)
                if len(r["feasible"]) >= MIN_CANDIDATES)
    n, rev, tau = conta(feasible, brittleness=-1)
    assert (n, rev) == (169, 112)
    por_celula = {c: np.median([t for t, k in tau["brittleness"] if k == c]) for _, c in tau["brittleness"]}
    cont = [round(v, 2) for c, v in por_celula.items() if c.startswith("continuous")]
    assert (len(cont), min(cont), max(cont)) == (4, 0.74, 0.88)
    assert [v for c, v in por_celula.items() if c.startswith("binary")] == pytest.approx([1.0] * 4)
    assert round(_json("h1_divergence")["material_reversal_rate_vs_brittleness"] * 169) == 112

    n, rev, tau = conta(_mixed_pools(), brittleness=-1, nvdic=-1, rrf=1, chance=-1, bw=1,
                        feasibility=1, gamma=1)
    assert (n, rev) == (466, 278)
    p = {m: _stats.sign_test_redundancy(_stats.per_cell_medians(*zip(*v)))["p_value"] for m, v in tau.items()}
    rejeita = {m for m, v in _stats.holm(p).items() if v}
    assert rejeita == {"nvdic", "rrf", "bw", "feasibility", "gamma"}
    assert rejeita == {m for m, v in _json("h4_head_to_head")["redundancy_decisions"].items() if v["non_redundant"]}


def test_mixed_decisions_at_three_thresholds():
    """O plano (R1) pede as decisoes, com Holm, em 0,90, 0,95 e 0,99. Em 0,90 so raio e bw passam."""
    diz(r"The decisions are the same at the threshold $0.99$, but not at $0.90$: there only the radius and "
        r"bw-robustness pass, so the rejections against $\Gamma$ ($12$ of $16$ cells, $p=0.038$ before Holm), "
        r"NVDIC, and the label depend on the threshold",
        r"at the thresholds $0.95$ and $0.99$ but not $0.90$, against NVDIC, the feasibility label, and the $\Gamma$ protection level",
        r"the redundancy null is rejected at $0.95$ but not at $0.90$ (Holm-corrected)",
        r"the evidence is for a median below $0.95$, not below $0.90$")
    cinco = {"nvdic", "rrf", "bw", "feasibility", "gamma"}
    for nome in ("h4_head_to_head", "h4_head_to_head_highs"):
        d = _json(nome)
        dec = redundancy_decisions(d["divergence_eta_vs_baselines"])
        assert dec == d["redundancy_decisions"]
        assert {t: {m for m, v in dec.items() if v["non_redundant_by_tau0"][t]} for t in ("0.90", "0.95", "0.99")} == {
            "0.90": {"rrf", "bw"}, "0.95": cinco, "0.99": cinco}
        s = d["divergence_eta_vs_baselines"]["gamma"]["sign_test"]["0.90"]
        assert (s["n_below"], s["n_cells"], round(s["p_value"], 3)) == (12, 16, 0.038)


def test_h1_prose():
    diz(r"has median $\tau_b=0.65$ on the rest", r"$64\%$ of them unordered",
        r"In the most pronounced case on the feasible pools (largest product of the two differences), brittleness prefers $\beta=14.1$ over $\beta=25.1$",
        r"$75\%$ of scenarios versus $88\%$, but its mean violation is larger, $4.71$ versus $3.50$")
    d = _json("h1_divergence")
    t = _json("tolerance_sensitivity")["h1"]["by_tolerance"]["1e-06"]
    assert round(t["medians"]["nvdic_lex"], 2) == 0.65
    assert round(t["other"]["nvdic_lex"]["nonranking"], 2) == 0.64
    ex = d["examples_material_reversals_vs_brittleness"][0]
    b, h = ex["brittleness_prefers"], ex["hardness_prefers"]
    assert (round(b["beta"], 1), round(h["beta"], 1)) == (14.1, 25.1)
    assert (round(h["realized_violation_rate"], 2), round(b["realized_violation_rate"], 2)) == (0.75, 0.88)
    assert (round(h["realized_mean_violation"], 2), round(b["realized_mean_violation"], 2)) == (4.71, 3.50)


def _median(cell):
    return cell["median"] if isinstance(cell, dict) else cell


def test_head_to_head_prose():
    diz(r"(at most $14$ of $466$ pools, about $3\%$, for every measure). The $14$ are NVDIC's",
        r"(at most $14$ of the $466$ pools, about $3\%$, for every measure, so $n\ge452$)",
        r"each of the two is non-ranking on $2\%$ of pools",
        r"$\Gamma$ is non-ranking on $9$ of the $466$ pools, as rarely as $\eta$",
        r"ahead only of brittleness ($0.66$--$0.67$) and NVDIC ($0.55$)",
        r"this oracle equals $1-\eta_{\mathrm{agg}}$",
        r"agreement is only $\tau_b=0.752$")
    d = _json("h4_head_to_head")
    n, nr = d["config"]["n_scored"], d["nonranking_fraction"]
    assert n == 466
    assert max(round(v * n) for v in nr.values()) == 14 == round(nr["nvdic"] * n)
    assert max(round(v * n) for k, v in nr.items() if not k.startswith("nvdic")) == 9
    assert round(nr["gamma"] * n) == round(nr["eta_weighted"] * n) == 9
    for dist, fam in d["head_to_head"].items():
        m = {k: _median(v) for k, v in fam["normalized_violation"].items()}
        assert {k for k in m if m[k] < m["eta_weighted"]} - {"nvdic_lex"} == {"brittleness", "nvdic"}, dist
    u = d["head_to_head"]["uniform"]
    assert round(_median(u["mean_violation"]["eta_aggregated"]), 3) == 0.752
    assert round(_median(u["normalized_violation"]["eta_aggregated"]), 3) == 0.999
    for nome in ("h4_head_to_head", "h4_head_to_head_highs"):
        bruto = json.dumps(_json(nome))
        assert "shared-numerator" in bruto and "near-tautology" not in bruto


def test_truncated_normal_sd():
    """w/6 e w/3 sao a escala antes do corte; o desvio da lei cortada e menor."""
    diz(r"\emph{before} truncation for an interval of width $w$ (after it, $0.164\,w$ and $0.248\,w$)")
    for sigma, esperado in ((1 / 6, 0.164), (1 / 3, 0.248)):
        c = 0.5 / sigma
        phi = math.exp(-c * c / 2) / math.sqrt(2 * math.pi)
        var = 1 - 2 * c * phi / math.erf(c / math.sqrt(2))
        assert round(sigma * math.sqrt(var), 3) == esperado


def test_block_b_prose():
    diz(r"in every (density~$\times$~mode) cell the share of strongly feasible candidates is lower at the "
        r"widest $\delta$ than at the narrowest, and the gap between the nominal and the fully protected "
        r"objective grows with $\delta$",
        r"$0.997\to0.977$ at density $0.5$, uncertain matrix, in the fixed-solutions sweep",
        r"$0.697\to0.818$ at density $0.3$, uncertain matrix",
        r"it stays at $1$ until the row can be violated and falls from there on")
    d = _json("block_b")
    celas = {}
    for r in sorted(d["rows"], key=lambda r: r["width"]):
        celas.setdefault((r["density"], r["mode"]), []).append(r)
    assert len(celas) == 4
    for rows in celas.values():
        assert rows[-1]["strong_candidate_frac"] < rows[0]["strong_candidate_frac"]
        gaps = [r["mean_gap"] for r in rows]
        assert gaps == sorted(gaps)
        a = [r["fixed_x_all_mu_nonpos_mean_eta"] for r in rows]
        b = [r["fixed_x_some_mu_pos_mean_eta"] for r in rows]
        assert a == sorted(a, reverse=True) and b == sorted(b)
    g = celas[(0.5, "general")]
    assert [round(g[i]["fixed_x_all_mu_nonpos_mean_eta"], 3) for i in (0, -1)] == [0.997, 0.977]
    g = celas[(0.3, "general")]
    assert [round(g[i]["fixed_x_some_mu_pos_mean_eta"], 3) for i in (0, -1)] == [0.697, 0.818]


def test_width_law_per_row():
    """Z = mu + sU: com mu < 0 a nota fica em 1 ate a linha poder ser violada, e so entao cai."""
    eta = lambda mu, s: 1.0 if mu + s <= 0 else 1 - ((mu + s) ** 2 / (4 * s) if mu > -s and mu < s
                                                     else mu) / (mu + s)
    neg = [eta(-1.0, s) for s in (0.5, 1.0, 1.5, 2.0, 3.0)]
    assert neg[:2] == [1.0, 1.0] and neg[1] > neg[2] > neg[3] > neg[4]
    assert eta(0.0, 0.5) == eta(0.0, 2.0) == 0.75
    pos = [eta(1.0, s) for s in (0.5, 1.0, 2.0)]
    assert pos == sorted(pos) and pos[0] < pos[-1]


def test_microgrid_neighbours():
    diz(r"in $450$ of $989$ usable neighbours ($45.5\%$)")
    d = _json("case_microgrid_sites")["old_instance_neighbours"]
    assert (d["counts"]["eta_right_brittleness_wrong"], d["n_used"]) == (450, 989)
    assert round(100 * d["fractions"]["eta_right_brittleness_wrong"], 1) == 45.5


def test_price_per_percentile():
    diz(r"$2{,}549$ on average up to $\tau=0.99$, and $2{,}552$ for the last one", tex=OPT)
    t = _json("eta_opt")["T3"]
    c = dict(zip(t["taus"], t["costs"]))
    assert round((c[0.99] - c[0.9]) / 9) == 2549
    assert round(t["soyster_cost"] - c[0.99]) == 2552


def test_highs_rerun():
    diz(r"gives the same decisions and the same medians for every measure",
        r"brittleness of $0.50$ (demand) and $0.53$ (travel time), against $0.52$ and $0.59$ with CBC",
        r"Every decision against the redundancy threshold is the same")
    a, b = _json("h4_head_to_head"), _json("h4_head_to_head_highs")
    shift = {}
    for dist, fam in a["head_to_head"].items():
        for oracle, ms in fam.items():
            for m, v in ms.items():
                w = b["head_to_head"][dist][oracle][m]
                shift[m] = max(shift.get(m, 0), abs(v["median"] - w["median"]))
    assert max(shift.values()) < 1e-6
    assert a["nonranking_fraction"] == b["nonranking_fraction"]
    dec = [{m: v["non_redundant"] for m, v in x["redundancy_decisions"].items()} for x in (a, b)]
    assert dec[0] == dec[1]
    a, b = _json("case_cvrp"), _json("case_cvrp_highs")
    for regime, esperado in (("demand", (0.52, 0.50)), ("travel_time", (0.59, 0.53))):
        s = [x[regime]["summary_kendall_tau_b_vs_eta"]["brittleness"]["median"] for x in (a, b)]
        assert tuple(round(v, 2) for v in s) == esperado
        dec = [{m: v["non_redundant"] for m, v in x[regime]["decisions_non_redundancy"].items()}
               for x in (a, b)]
        assert dec[0] == dec[1]


def test_gamma_same_for_both_solvers(monkeypatch):
    diz(r"with the corrected one they agree on every candidate")
    cbc = list(_mixed_pools())
    monkeypatch.setenv("HARDNESS_SOLVER", "highs")
    for (p, xa, _), (_, xb, _) in zip(cbc, _mixed_pools(), strict=True):
        assert np.abs(xa - xb).max() < 1e-6                       # os mesmos candidatos, na mesma ordem
        ga, gb = ([gamma_protection(p, x)["value"] for x in xs] for xs in (xa, xb))
        assert ga == pytest.approx(gb, abs=1e-6)


def test_gamma_three_rules():
    """O Gamma corrigido e o principal; o apendice da as tres versoes; a vantagem da nota encolheu."""
    diz(r"cannot rank $114$, $7$, and $9$ of the $466$ pools and have median $\tau_b$ with the violation rate of "
        r"$0.632$--$0.764$, $0.784$--$0.840$, and $0.820$--$0.863$ across the evaluation distributions",
        r"ahead by $0.010$ (copula $\rho=0.9$) to $0.102$ (reference measure)",
        r"smaller than an earlier version reported, $0.01$ to $0.10$ in median Kendall $\tau_b$, and on the binary instances "
        r"both that level and the plain weak/strong feasibility label are ahead",
        r"violation rates is small ($0.01$ to $0.10$ in median $\tau_b$) and turns into a deficit on the binary instances, "
        r"where the weak/strong feasibility label is ahead as well",
        r"leads the $\Gamma$ protection level by only $0.01$ to $0.10$, less than an earlier version reported, and trails it on "
        r"normalized magnitude and on the binary instances, where the weak/strong feasibility label is ahead of hardness too",
        r"$0.84$ versus $0.72$--$0.73$", r"Its range is $0.77$--$0.82$ versus $0.89$--$0.91$",
        r"(cluster CI $[0.70,\,1.00]$ under the reference measure)")
    d, h = _json("gamma_rules"), _json("h4_head_to_head")["head_to_head"]
    assert d["n_pools"] == 466
    esperado = {"registered": (114, 107, 0.632, 0.764), "A": (7, 16, 0.784, 0.840), "B": (9, 0, 0.820, 0.863)}
    for r, v in d["rules"].items():
        t = v["median_tau_b"]["violation_rate"].values()
        assert (v["n_pools_cannot_rank"], v["n_pools_strong_below_nonstrong"],
                round(min(t), 3), round(max(t), 3)) == esperado[r]
    faixa = {}
    for dist, fam in h.items():
        for o, ms in fam.items():
            assert ms["gamma"]["median"] == pytest.approx(d["rules"]["B"]["median_tau_b"][o][dist], abs=1e-12)
            faixa.setdefault(o, []).append((ms["eta_weighted"]["median"], ms["gamma"]["median"]))
        assert all(v["median"] <= fam["violation_rate"]["eta_weighted"]["median"] + 1e-9
                   for v in fam["violation_rate"].values()), dist
    dif = {dist: round(f["violation_rate"]["eta_weighted"]["median"] - f["violation_rate"]["gamma"]["median"], 3)
           for dist, f in h.items()}
    assert (min(dif, key=dif.get), min(dif.values())) == ("copula_r09", 0.010) and max(dif.values()) == dif["uniform"] == 0.102
    lim = {o: [round(f(c), 2) for c in zip(*v) for f in (min, max)] for o, v in faixa.items()}
    assert lim == {"violation_rate": [0.87, 0.92, 0.82, 0.86], "mean_violation": [0.89, 0.91, 0.77, 0.82],
                   "normalized_violation": [0.72, 0.73, 0.84, 0.84]}
    ic = h["uniform"]["violation_rate"]["gamma"]
    assert (round(ic["ci_lower"], 2), round(ic["ci_upper"], 2)) == (0.70, 1.00)


def test_gamma_binary_cells():
    diz(r"On all eight binary cells $\Gamma$ is ahead (cell medians $1.00$, against $0.88$--$0.92$ for $\eta_{\mathrm w}$), "
        r"and so is the feasibility label ($1.00$); on all eight continuous cells $\eta_{\mathrm w}$ is ahead of $\Gamma$ "
        r"($0.79$--$0.95$ against $0.62$--$0.79$)",
        r"Most binary candidates are violated either never or practically always")
    pools = list(_mixed_pools())
    celulas = np.unique([c for *_, c in pools])                   # a ordem de cell_medians
    bina = np.array([c.startswith("binary") for c in celulas])
    assert (bina.sum(), bina.size) == (8, 16)
    med = {m: np.array([f["violation_rate"][m]["cell_medians"] for f in
                        _json("h4_head_to_head")["head_to_head"].values()])
           for m in ("eta_weighted", "gamma", "feasibility")}
    for nome, lado, esperado in (("eta_weighted", bina, (0.88, 0.92)), ("gamma", bina, (1.0, 1.0)),
                                 ("feasibility", bina, (1.0, 1.0)), ("eta_weighted", ~bina, (0.79, 0.95)),
                                 ("gamma", ~bina, (0.62, 0.79))):
        v = med[nome][:, lado]
        assert (round(v.min(), 2), round(v.max(), 2)) == esperado, nome
    assert (med["gamma"] > med["eta_weighted"])[:, bina].all() and (med["gamma"] < med["eta_weighted"])[:, ~bina].all()
    extremos = []
    for i, (p, xs, c) in enumerate(pools):
        if c.startswith("binary"):
            A, b = sample_scenarios(p, 1000, i)
            for x in xs:
                taxa = ((A @ x - b) > p.row_tol(x)).any(axis=1).mean()
                extremos.append(taxa == 0 or taxa > 0.99)
    assert np.mean(extremos) > 0.8


def test_radius_and_rows_without_uncertainty():
    """A correcao do raio nao muda nenhum plano do H1, dos conjuntos mistos e da microrrede."""
    diz(r"It alters no radius in the divergence test, the head-to-head, or the microgrid study: some plans there have "
        r"rows without uncertainty, but in none of them is such a row tight at the nominal data")
    d = _json("check_radius_rows")
    assert set(d) == {f"{k}_{s}" for k in ("h1", "h1_sizes", "mixed") for s in ("cbc", "highs")} | {
        "microgrid_sites", "microgrid_example"}
    assert all(v["n_plans"] > 0 and v["n_with_tight_certain_row"] == v["n_radius_changed"] == 0
               and v["max_change"] < 1e-12 for v in d.values())


def test_radius_on_routes():
    """Com o raio corrigido, ele ordena as rotas e e a medida mais proxima da nota."""
    diz(r"median $\tau_b=0.87$ (CI $[0.79,0.94]$, one pool unordered), still below the threshold ($p=0.02$)",
        r"The radius is again the closest, $\tau_b=0.91$ (CI $[0.87,0.93]$)",
        r"Its median $\tau_b$ with $\eta$ is $0.74$--$1.00$ under demand and $0.87$--$0.97$ under travel time, and it reaches the "
        r"redundancy threshold in five of the seven families at $k=8$ under demand (exactly $1.00$ in four) and in two under travel time",
        r"In all $199$ subsampled instance--regime pairs the two share a best route",
        r"orders $198$ of the $199$ pools", r"at or above $0.95$ in five of the nine cells",
        r"with brittleness, $0.90$ and $1.00$ with the radius",
        r"at $k=8$ under demand the two orders coincide on at least half of the pools in four of the seven families",
        r"on Set~A at $k=8$ redundancy is rejected in both regimes",
        r"The radius is closer to $\eta$ than brittleness is in every one of these cells",
        r"on routing instances with uncertain demand, that radius gives the same order as hardness on at least half "
        r"of the instances in four of seven families",
        r"under demand uncertainty the two give the same order on at least half of the instances in four of the seven families")
    c = _json("case_cvrp")
    for regime, esperado in (("demand", (0.87, 0.79, 0.94, 26)), ("travel_time", (0.91, 0.87, 0.93, 27))):
        s = c[regime]["summary_kendall_tau_b_vs_eta"]
        r = s["rrf"]
        assert (*(round(r[k], 2) for k in ("median", "ci_lower", "ci_upper")), r["n_rankable"]) == esperado
        assert r["median"] == max(v["median"] for v in s.values() if v["n_rankable"])
        assert c[regime]["decisions_non_redundancy"]["rrf"]["non_redundant"] and r["top1_disagreement_rate"] == 0
    assert round(c["demand"]["summary_kendall_tau_b_vs_eta"]["rrf"]["p_redundant"], 2) == 0.02
    suite = _json("case_cvrp_suite")["suite"]
    sub = [j for j in suite if j["k"] != "full"]
    for regime, faixa, passa in (("demand", (0.74, 1.00), 5), ("travel_time", (0.87, 0.97), 2)):
        med = [j["modes"][regime]["rrf"]["median"] for j in sub]
        assert (round(min(med), 2), round(max(med), 2)) == faixa and sum(v >= 0.95 for v in med) == passa
        assert passa == sum(j["modes"][regime]["rrf"]["median"] >= 0.95 for j in sub if j["k"] == 8)
        assert all(j["modes"][regime]["rrf"]["top1_disagreement_rate"] == 0 for j in sub)
    # tau_b <= 1, entao mediana 1 exige tau_b = 1 em pelo menos metade dos conjuntos que o raio ordena;
    # nestas quatro familias ele ordena todos, e a metade vale para as instancias. So na demanda, com k=8
    assert [(r, j["k"]) for j in sub for r, m in j["modes"].items() if m["rrf"]["median"] == 1] == [("demand", 8)] * 4
    assert all(m["rrf"]["n_rankable"] == m["n_scored"] for j in sub for m in j["modes"].values() if m["rrf"]["median"] == 1)
    assert all(m["rrf"]["median"] > m["brittleness"]["median"] for j in sub for m in j["modes"].values())
    blocos = [m for j in sub for m in j["modes"].values()]
    assert (sum(m["rrf"]["n_rankable"] for m in blocos), sum(m["n_scored"] for m in blocos)) == (198, 199)
    cheia = next(j for j in suite if j["k"] == "full")["modes"]
    assert [round(cheia[r]["rrf"]["median"], 2) for r in ("demand", "travel_time")] == [0.90, 1.00]


def test_best_routes():
    diz(r"Hardness and worst-case brittleness pick different best routes in $3$ of $27$ instances under demand and in $1$ of $27$ under travel time "
        r"($2$ and $0$ with the pools generated by HiGHS instead of CBC)")
    for nome, esperado in (("case_cvrp", (3, 1)), ("case_cvrp_highs", (2, 0))):
        d = _json(nome)
        assert tuple(round(27 * d[r]["summary_kendall_tau_b_vs_eta"]["brittleness"]["top1_disagreement_rate"])
                     for r in ("demand", "travel_time")) == esperado


def test_cvrp_rows_have_at_most_one_uncertain_term():
    diz(r"each constraint carries at most one uncertain term ($K_j\le1$)")
    from experiments.case_cvrp import load_vendored
    for nome in ("cvrp_smoke", "cvrp_smoke_traveltime"):
        out = load_vendored(ROOT / "experiments" / "data" / f"{nome}.json")
        p = next(q for q in (out if isinstance(out, tuple) else (out,)) if hasattr(q, "ub_A"))
        k = (p.ub_A > p.lb_A).sum(axis=1) + (p.ub_b > p.lb_b)
        assert k.max() == 1 and k.min() == 0, nome
