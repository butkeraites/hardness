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
    return "--" if v is None else f"{v:.{nd}f}"


def _write(name: str, body: str) -> None:
    TABLES_DIR.mkdir(parents=True, exist_ok=True)
    (TABLES_DIR / name).write_text(body)
    print(f"  wrote tables/{name}")


def tab_head_to_head() -> None:
    res = _load("h4_head_to_head.json")
    if not res:
        return
    dists = res["config"]["eval_dists"]
    for metric, fname in (("violation_rate", "tab_head_to_head.tex"),
                          ("mean_violation", "tab_head_to_head_magnitude.tex")):
        lines = [r"\begin{tabular}{l" + "c" * len(dists) + "}", r"\hline",
                 "measure & " + " & ".join(DIST_LABELS.get(d, d) for d in dists) + r" \\",
                 r"\hline"]
        for meas, label in MEASURE_LABELS.items():
            cells = []
            for d in dists:
                s = res["head_to_head"][d][metric].get(meas, {})
                med = s.get("median")
                flag = (r"$^{\dagger}$" if (metric == "mean_violation" and d == "uniform"
                                            and meas == "eta_aggregated") else "")
                cells.append(_fmt(med) + flag)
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
    lines = [r"\begin{tabular}{ccccccccc}", r"\hline",
             r"$\delta$ & density & mode & "
             r"$\bar\eta$ ($\mu_j\le 0$) & $\bar\eta$ (some $\mu_j>0$) & $\bar\eta$ (pooled) & "
             r"weak & strong & mean gap \\",
             r"\hline"]
    for r in res["rows"]:
        lines.append(
            f"{r['width']:.2f} & {r['density']:.2f} & {r['mode']} & "
            f"{_fmt(r['field_all_mu_nonpos_mean_eta'], 3)} & "
            f"{_fmt(r['field_some_mu_pos_mean_eta'], 3)} & "
            f"{_fmt(r['field_pooled_mean_eta'], 3)} & "
            f"{r['weak_feasible_frac']:.2f} & {r['strong_feasible_frac']:.2f} & "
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
                f"{r['brittleness']:.2f} & {r['gamma']:.2f} & {r['feasibility']} & "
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
        lines.append(
            f"{r['family']} & {r['k']} & {r['dem_n']} & {_fmt(r['dem_brit'])} & "
            f"{_pct(r['dem_nvdic_nonrank'])} & {r['tt_n']} & {_fmt(r['tt_brit'])} & "
            f"{_fmt(r['tt_nvdic'])} & {_pct(r['tt_nvdic_nonrank'])} & "
            f"{_fmt(r['dem_valid'])} & {_fmt(r['tt_valid'])}".replace("%", r"\%") + r" \\")
    lines += [r"\hline", r"\end{tabular}"]
    _write("tab_cvrp_breadth.tex", "\n".join(lines) + "\n")


def main() -> int:
    print("Emitting paper tables from results/*.json:")
    tab_head_to_head()
    tab_block_b()
    tab_h3()
    tab_microgrid()
    tab_cvrp_breadth()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
