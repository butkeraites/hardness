"""Emit every paper table as a generated .tex artifact (R1, backlog E8 / referee Major 5).

The submitted manuscript's tables were hand-transcribed from result JSONs — the failure
mode that produced the Block-B text/table contradiction. This emitter is the single
place numbers are rounded and formatted; ``main.tex`` consumes the artifacts via
``\\input{tables/...}`` so a regenerated result cannot diverge from the printed table.

Reads ``experiments/results/*.json`` (whatever exists; missing inputs are reported and
skipped) and writes ``docs/Study_of_hardness/tables/*.tex``.

Run: python experiments/make_tables.py   (or `make experiments-tables`)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

RESULTS_DIR = Path(__file__).resolve().parent / "results"
TABLES_DIR = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "tables"

MEASURE_LABELS = {
    "eta_weighted": r"$\eta_{\mathrm{w}}$ (primary)",
    "eta_aggregated": r"$\eta_{\mathrm{agg}}$",
    "brittleness": "brittleness",
    "nvdic": "NVDIC",
    "rrf": "RRF",
    "chance": r"chance $(1{-}\varepsilon)$-quantile",
    "bw": "bw-robustness",
    "feasibility": "feasibility label",
    "gamma": r"$\Gamma$-protection",
}
DIST_LABELS = {
    "uniform": "uniform",
    "truncnorm_peaked": r"tr.\ normal $\sigma{=}w/6$",
    "truncnorm_broad": r"tr.\ normal $\sigma{=}w/3$",
    "copula_r05": r"copula $\rho{=}.5$",
    "copula_r09": r"copula $\rho{=}.9$",
    "adversarial_e10": r"advers.\ $\varepsilon{=}.1$",
    "adversarial_e25": r"advers.\ $\varepsilon{=}.25$",
}


def _load(name: str) -> Optional[Dict[str, Any]]:
    path = RESULTS_DIR / name
    if not path.exists():
        print(f"  [skip] {name} not found")
        return None
    return json.loads(path.read_text())


def _fmt(v: Optional[float], nd: int = 2) -> str:
    if v is None or (isinstance(v, float) and v != v):  # None ou NaN
        return "--"
    return f"{v:.{nd}f}"


CHECK_MODE = False
_CHECK_FAILURES: List[str] = []


def _write(name: str, body: str) -> None:
    path = TABLES_DIR / name
    if CHECK_MODE:
        on_disk = path.read_text() if path.exists() else None
        if on_disk != body:
            _CHECK_FAILURES.append(name)
            print(f"  STALE tables/{name} (committed file differs from regenerated output)")
        else:
            print(f"  ok tables/{name}")
        return
    TABLES_DIR.mkdir(parents=True, exist_ok=True)
    path.write_text(body)
    print(f"  wrote tables/{name}")


def tab_head_to_head() -> None:
    res = _load("h4_head_to_head.json")
    if not res:
        return
    dists = res["config"]["eval_dists"]
    # marcadores de tautologia (politica em h4 config["by_construction_flags"], R4 Claim 6):
    # dagger = quase-tautologia (magnitude bruta x eta_agg sob uniform);
    # ddagger = tautologia plena (magnitude normalizada x eta_agg sob uniform).
    flags = {("mean_violation", "uniform", "eta_aggregated"): r"$^{\dagger}$",
             ("normalized_violation", "uniform", "eta_aggregated"): r"$^{\ddagger}$"}
    for metric, fname in (("violation_rate", "tab_head_to_head.tex"),
                          ("mean_violation", "tab_head_to_head_magnitude.tex"),
                          ("normalized_violation", "tab_head_to_head_normalized.tex")):
        # tolerante a artefato antigo: o bloco do terceiro oraculo so existe pos re-run R4
        if not all(metric in res["head_to_head"].get(d, {}) for d in dists):
            print(f"  [skip] metric '{metric}' not in artifact (pre-R4 run)")
            continue
        lines = [r"\begin{tabular}{l" + "c" * len(dists) + "}", r"\hline",
                 "measure & " + " & ".join(DIST_LABELS.get(d, d) for d in dists) + r" \\",
                 r"\hline"]
        for meas, label in MEASURE_LABELS.items():
            cells = []
            for d in dists:
                s = res["head_to_head"][d][metric].get(meas, {})
                med = s.get("median")
                flag = flags.get((metric, d, meas), "")
                # 3 decimais: a 2 as colunas adversariais parecem duplicar a uniforme
                # (referee R2, II.D) e o empate exato eta_w/chance fica invisivel.
                cells.append(_fmt(med, 3) + flag)
            lines.append(f"{label} & " + " & ".join(cells) + r" \\")
        lines += [r"\hline", r"\end{tabular}"]
        _write(fname, "\n".join(lines) + "\n")
    # companion: nonranking fractions (degeneracy is reported, never scored as agreement)
    nr = res["nonranking_fraction"]
    lines = [r"\begin{tabular}{lc}", r"\hline",
             r"measure & non-ranking fraction \\", r"\hline"]
    for meas, label in MEASURE_LABELS.items():
        if nr.get(meas):
            lines.append(f"{label} & {nr[meas]:.2f}" + r" \\")
    lines += [r"\hline", r"\end{tabular}"]
    _write("tab_head_to_head_nonranking.tex", "\n".join(lines) + "\n")


def tab_block_b() -> None:
    res = _load("block_b.json")
    if not res:
        return
    # A coluna de calibracao e a fracao FORTEMENTE viavel a nivel de candidato:
    # as colunas de existencia por instancia (weak/strong) sao 1.00 em toda celula
    # deste grid e nao carregam informacao impressa (referee R2, II.F.4).
    lines = [r"\begin{tabular}{cccccccc}", r"\hline",
             r"$\delta$ & density & mode & "
             r"$\bar\eta$ ($\mu_j\le 0$) & $\bar\eta$ (some $\mu_j>0$) & $\bar\eta$ (pooled) & "
             r"strong cand.\ share & mean gap \\",
             r"\hline"]
    for r in res["rows"]:
        lines.append(
            f"{r['width']:.2f} & {r['density']:.2f} & {r['mode']} & "
            f"{_fmt(r['field_all_mu_nonpos_mean_eta'], 3)} & "
            f"{_fmt(r['field_some_mu_pos_mean_eta'], 3)} & "
            f"{_fmt(r['field_pooled_mean_eta'], 3)} & "
            f"{_fmt(r.get('strong_candidate_frac'), 2)} & "
            f"{_fmt(r['mean_gap'], 2)}" + r" \\")
    lines += [r"\hline", r"\end{tabular}"]
    _write("tab_blockB.tex", "\n".join(lines) + "\n")


def tab_h3() -> None:
    res = _load("h3_oos.json")
    if not res or "per_dist_delta" not in res:
        return
    dists = res["config"]["eval_dists"]
    baselines = list(next(iter(res["per_dist_delta"].values())))
    lines = [r"\begin{tabular}{l" + "c" * len(dists) + "}", r"\hline",
             r"$\eta$ vs & " + " & ".join(DIST_LABELS.get(d, d) for d in dists) + r" \\",
             r"\hline"]
    for M in baselines:
        cells = []
        for d in dists:
            s = res["per_dist_delta"][d][M]
            cells.append(f"{s['wins']}/{s['ties']}/{s['losses']}")
        lines.append(f"{MEASURE_LABELS.get(M, M)} & " + " & ".join(cells) + r" \\")
    lines += [r"\hline", r"\end{tabular}"]
    _write("tab_h3.tex", "\n".join(lines) + "\n")


def tab_microgrid() -> None:
    res = _load("case_microgrid.json")
    if not res:
        return
    for panel, fname in (("frontier", "tab_microgrid_frontier.tex"),
                         ("legacy", "tab_microgrid_legacy.tex")):
        plans = res[panel]["plans"]
        lines = [r"\begin{tabular}{lcccccccc}", r"\hline",
                 r"plan & cost & $\eta_{\mathrm{w}}$ & $\eta_{\mathrm{agg}}$ & "
                 r"$P(\mathrm{viol})$ & $\beta$ & $\Gamma$ & feas.\ & "
                 r"realized $P$ / $\mathbb{E}[S]$ \\",
                 r"\hline"]
        order = sorted(plans, key=lambda k: -plans[k]["eta_weighted"])
        for name in order:
            r = plans[name]
            label = name.replace("_", r"\_")
            lines.append(
                f"{label} & {r['cost']:.1f} & {r['eta_weighted']:.3f} & "
                f"{r['eta_aggregated']:.3f} & {r['p_violation_any_independent']:.2f} & "
                # Gamma a 3 decimais: a 2 os quatro planos viaveis imprimem 0.02 e a
                # coluna parece constante/igual ao RRF (referee R2, II.E).
                f"{r['brittleness']:.2f} & {r['gamma']:.3f} & {r['feasibility']} & "
                f"{r['realized_violation_rate']:.2f} / "
                f"{r['realized_expected_shortfall']:.2f}" + r" \\")
        lines += [r"\hline", r"\end{tabular}"]
        _write(fname, "\n".join(lines) + "\n")


def tab_cvrp_breadth() -> None:
    res = _load("case_cvrp_suite.json")
    if not res:
        return
    from experiments.case_cvrp import breadth_table_rows
    rows = breadth_table_rows(res)
    lines = [r"\begin{tabular}{lc|ccc|cccc|cc}", r"\hline",
             r"family & $k$ & \multicolumn{3}{c|}{demand: $n$, $\tau_\beta$, NVDIC-nr} & "
             r"\multicolumn{4}{c|}{travel: $n$, $\tau_\beta$, $\tau_{\mathrm{NVDIC}}$, nr} & "
             r"\multicolumn{2}{c}{validity (d/t)} \\",
             r"\hline"]
    def _pct(v: Any) -> str:
        try:
            if v is None or v != v:  # None or NaN
                return "--"
            return f"{v:.0%}"
        except TypeError:
            return "--"

    for r in rows:
        if r.get("error"):
            lines.append(
                f"{r['family']} & {r['k']} & \\multicolumn{{9}}{{c}}{{attempted; "
                "candidate-route generation exceeded the MILP budget (see artifact)} \\\\")
            continue
        # full^h: tier full-instance pontuado com pool heuristico (savings+sweep, sem
        # MILP) apos a tentativa MILP estourar o orcamento (R4 Claim 13; nota no JSON).
        k_cell = r"full$^{\mathrm{h}}$" if r.get("heuristic_pool") else r["k"]
        lines.append(
            f"{r['family']} & {k_cell} & {r['dem_n']} & {_fmt(r['dem_brit'])} & "
            f"{_pct(r['dem_nvdic_nonrank'])} & {r['tt_n']} & {_fmt(r['tt_brit'])} & "
            f"{_fmt(r['tt_nvdic'])} & {_pct(r['tt_nvdic_nonrank'])} & "
            f"{_fmt(r['dem_valid'])} & {_fmt(r['tt_valid'])}".replace("%", r"\%") + r" \\")
    lines += [r"\hline", r"\end{tabular}"]
    _write("tab_cvrp_breadth.tex", "\n".join(lines) + "\n")


def tab_eta_opt() -> None:
    """Curva preco-da-hardness de RC(tau) (secao Optimization over hardness, E9-S13)."""
    res = _load("eta_opt.json")
    if not res:
        return
    t3 = res["T3"]

    def _money(v: float) -> str:
        return f"{v:,.0f}".replace(",", "{,}")

    taus = t3["taus"]
    lines = [r"\begin{tabular}{l" + "c" * len(taus) + "c}", r"\hline",
             r"$\tau$ & " + " & ".join(f"${t:g}$" for t in taus) +
             r" & Soyster \\",
             r"\hline",
             r"$c^*(\tau)$ & " + " & ".join(_money(c) for c in t3["costs"]) +
             f" & {_money(t3['soyster_cost'])}" + r" \\",
             r"\hline", r"\end{tabular}"]
    _write("tab_eta_opt.tex", "\n".join(lines) + "\n")


def tab_microgrid_opt() -> None:
    """Epilogo de otimizacao da microrrede: curva RC(tau) + precos duais (E9-S14)."""
    res = _load("case_microgrid.json")
    if not res or "optimization" not in res:
        print("  [skip] optimization block not in case_microgrid.json (pre-R5 run)")
        return
    opt = res["optimization"]
    taus = opt["taus"]
    lines = [r"\begin{tabular}{l" + "c" * len(taus) + "c}", r"\hline",
             r"$\tau$ & " + " & ".join(f"${t:g}$" for t in taus) + r" & Soyster \\",
             r"\hline",
             r"$c^*(\tau)$ & " + " & ".join(f"{c:.1f}" for c in opt["costs"]) +
             f" & {opt['soyster_cost']:.1f}" + r" \\"]
    period_labels = ("summer afternoon", "winter evening")
    for j, lbl in enumerate(period_labels):
        cells = " & ".join(f"{p[j]:.1f}" for p in opt["prices_per_tau"])
        lines.append(rf"$\partial c^*/\partial\tau_j$ ({lbl}) & " + cells + r" & -- \\")
    lines += [r"\hline", r"\end{tabular}"]
    _write("tab_microgrid_opt.tex", "\n".join(lines) + "\n")


def main(argv: Optional[List[str]] = None) -> int:
    global CHECK_MODE
    args = list(sys.argv[1:] if argv is None else argv)
    CHECK_MODE = "--check" in args
    _CHECK_FAILURES.clear()  # main() pode ser chamado mais de uma vez in-process (pytest)
    verb = "Checking" if CHECK_MODE else "Emitting"
    print(f"{verb} paper tables from results/*.json:")
    tab_head_to_head()
    tab_block_b()
    tab_h3()
    tab_microgrid()
    tab_cvrp_breadth()
    tab_eta_opt()
    tab_microgrid_opt()
    if CHECK_MODE and _CHECK_FAILURES:
        print(f"FAIL: {len(_CHECK_FAILURES)} stale table(s): {', '.join(_CHECK_FAILURES)}")
        print("Run `python experiments/make_tables.py` and commit the regenerated tables.")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
