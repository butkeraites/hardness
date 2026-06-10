"""Closed-form microgrid-sizing case study (Track 1), redesigned for revision R1.

The submitted version was confounded (referee Major 7): the five plans spanned costs
50.5–56.2 (an 11% spread, described as "essentially equal"), and the realized-robustness
ranking coincided exactly with the cost ranking — "rank by capital cost" scored a
Spearman rho of 1.00 with the ground truth, equal to eta and with no probability theory
at all. This redesign:

1. makes a genuine ISO-COST FRONTIER the primary panel
   (``hardness_fechado.microgrid_isocost_plans``: identical capital cost by
   construction, solar share swept 0 -> 1), where cost is constant and hence formally
   non-ranking — any separation comes from the uncertainty structure;
2. keeps the original five plans as a clearly-labeled SECONDARY panel ("cost-graded"),
   with COST AS AN EXPLICIT COMPETITOR column that reproduces the referee's confound
   verbatim (the rho = 1.00 is printed, not hidden);
3. co-reports P(violation) next to eta everywhere (referee Major 8): the closed form
   yields per-constraint P(Z_j > 0) = 1 - F_j(0) for free, plus the row-independent
   P(any violation); the MC realized rate is the independent check;
4. emits the per-constraint NVDIC components so the paper can SHOW the NVDIC = 0
   computation for weakly feasible plans (referee Minor 8).

Headlines are computed from the data, never hard-coded: whatever the frontier shows is
what the JSON (and the paper) reports.

Run: python experiments/case_microgrid.py
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict

import numpy as np
from scipy.stats import spearmanr

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem, score
from baselines.cost import make_cost_scorer
from experiments.sampler import sample_scenarios, violation_tensor
from hardness_com_sampling import compute_hardness_from_violations
from hardness_fechado import microgrid_isocost_plans, microgrid_sizing_problem

RESULTS_DIR = Path(__file__).resolve().parent / "results"
IMG_DIR = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "img"

XCHECK_SEED = 20260607      # closed-form vs sampling cross-check
XCHECK_SCENARIOS = 200_000
EVAL_SEED = 99_991          # independent realized-robustness ground truth
EVAL_SCENARIOS = 200_000
ISOCOST_BUDGET = 50.0       # frontier capital budget (registered in REPRODUCE.md)
RD = 6                      # decimal rounding for cross-architecture stability

BASELINE_NAMES = ["brittleness", "nvdic", "rrf", "feasibility", "gamma", "cost"]


def _problem(inst: Dict[str, Any]) -> Problem:
    return Problem(lb_A=inst["lb_A"], ub_A=inst["ub_A"], lb_b=inst["lb_b"], ub_b=inst["ub_b"])


def _score_panel(inst: Dict[str, Any], prob: Problem, plans: Dict[str, np.ndarray],
                 Ax: np.ndarray, bx: np.ndarray, Ag: np.ndarray, bg: np.ndarray,
                 ) -> Dict[str, Dict[str, Any]]:
    calc, cost = inst["calc"], inst["cost"]
    rows: Dict[str, Dict[str, Any]] = {}
    for name, x in plans.items():
        x = np.asarray(x, dtype=float)
        res_w = calc.hardness(x, mode="weighted")
        res_a = calc.hardness(x, mode="aggregated")
        pis = np.asarray(res_a["pis"], dtype=float)
        gx = violation_tensor(prob, x, Ax, bx)
        eta_smp = float(compute_hardness_from_violations(gx)["hardness"][0])

        sc = score(prob, x, BASELINE_NAMES)
        gg = violation_tensor(prob, x, Ag, bg)
        viol_rate = float((gg > 0.0).any(axis=1).mean())
        exp_shortfall = float(np.maximum(gg, 0.0).sum(axis=1).mean())

        rows[name] = dict(
            capacity_MW=dict(zip(inst["var_names"], [float(v) for v in x])),
            cost=round(float(cost @ x), RD),
            eta_weighted=round(float(res_w["eta"]), RD),
            eta_aggregated=round(float(res_a["eta"]), RD),
            eta_sampling=round(eta_smp, RD),
            # Major 8: eta is a magnitude statement — always co-report P(violation).
            p_violation_per_constraint=[round(float(v), RD)
                                        for v in res_w["p_violation_per_constraint"]],
            p_violation_any_independent=round(float(1.0 - np.prod(pis)), RD),
            expected_violation_per_constraint=[round(float(v), RD)
                                               for v in res_w["expected_violation_per_constraint"]],
            brittleness=round(float(sc["brittleness"]["value"]), RD),
            nvdic=round(float(sc["nvdic"]["value"]), RD),
            nvdic_components=sc["nvdic"]["components_per_constraint"],
            rrf=round(float(sc["rrf"]["value"]), RD),
            gamma=round(float(sc["gamma"]["value"]), RD),
            feasibility=int(sc["feasibility"]["value"]),
            realized_violation_rate=round(viol_rate, RD),
            realized_expected_shortfall=round(exp_shortfall, RD),
        )
    return rows


def _panel_headline(rows: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Data-driven headline for one panel: who each measure picks, and each measure's
    Spearman rho against realized robustness (higher rho = tracks the ground truth)."""
    feas = {n: r for n, r in rows.items() if r["feasibility"] >= 1}
    pool = feas if feas else rows
    names = list(pool)
    short = np.array([pool[n]["realized_expected_shortfall"] for n in names])

    def _rho(vals: np.ndarray, higher_better: bool) -> Any:
        v = vals if higher_better else -vals
        if np.ptp(v) == 0.0 or np.ptp(short) == 0.0:
            return None  # non-ranking on this panel (degenerate — reported, not scored)
        return round(float(spearmanr(v, -short).statistic), RD)

    eta_w = np.array([pool[n]["eta_weighted"] for n in names])
    eta_a = np.array([pool[n]["eta_aggregated"] for n in names])
    brit = np.array([pool[n]["brittleness"] for n in names])
    cost = np.array([pool[n]["cost"] for n in names])
    gam = np.array([pool[n]["gamma"] for n in names])

    return dict(
        n_feasible=len(feas),
        # eta-best by the PRIMARY engine (weighted, p_j = 1/m); aggregated reported too.
        eta_best=max(pool, key=lambda n: pool[n]["eta_weighted"]),
        eta_aggregated_best=max(pool, key=lambda n: pool[n]["eta_aggregated"]),
        brittleness_best=min(pool, key=lambda n: pool[n]["brittleness"]),
        realized_best=min(pool, key=lambda n: pool[n]["realized_expected_shortfall"]),
        cost_constant=bool(np.ptp(cost) < 1e-9),
        spearman_vs_realized=dict(
            eta_weighted=_rho(eta_w, True),
            eta_aggregated=_rho(eta_a, True),
            brittleness=_rho(brit, False),
            # The referee's confound baseline is "rank by capital cost: more spend,
            # more robust" — spend as a robustness proxy (higher = better). On the
            # legacy panel this prints the rho = 1.00 verbatim; on the frontier it
            # is non-ranking (None).
            cost_spend_proxy=_rho(cost, True),
            gamma=_rho(gam, True),
        ),
        nvdic_all_zero_feasible=bool(all(r["nvdic"] == 0.0 for r in feas.values()))
        if feas else None,
    )


def run(xcheck_scenarios: int = XCHECK_SCENARIOS, eval_scenarios: int = EVAL_SCENARIOS,
        xcheck_seed: int = XCHECK_SEED, eval_seed: int = EVAL_SEED) -> Dict[str, Any]:
    inst = microgrid_sizing_problem()
    prob = _problem(inst)
    make_cost_scorer(inst["cost"])  # register the explicit competitor for this run

    Ax, bx = sample_scenarios(prob, xcheck_scenarios, xcheck_seed)
    Ag, bg = sample_scenarios(prob, eval_scenarios, eval_seed)

    frontier_plans = microgrid_isocost_plans(budget=ISOCOST_BUDGET)
    frontier = _score_panel(inst, prob, frontier_plans, Ax, bx, Ag, bg)
    legacy = _score_panel(inst, prob, inst["plans"], Ax, bx, Ag, bg)

    xcheck_max_delta = max(
        abs(r["eta_aggregated"] - r["eta_sampling"])
        for r in list(frontier.values()) + list(legacy.values())
    )

    return dict(
        config=dict(xcheck_seed=xcheck_seed, xcheck_scenarios=xcheck_scenarios,
                    eval_seed=eval_seed, eval_scenarios=eval_scenarios,
                    isocost_budget=ISOCOST_BUDGET,
                    periods=[p["name"] for p in inst["periods"]]),
        closed_form_vs_sampling_max_abs_delta=round(float(xcheck_max_delta), RD),
        frontier=dict(plans=frontier, headline=_panel_headline(frontier),
                      note="primary panel: identical capital cost by construction; "
                           "cost is non-ranking here"),
        legacy=dict(plans=legacy, headline=_panel_headline(legacy),
                    note="secondary panel: the submitted cost-graded plans; the cost "
                         "column makes the referee's confound explicit"),
    )


def _figure(res: Dict[str, Any]) -> None:
    """Empirical shortfall CDF for the frontier's eta-best vs brittleness-best plans
    (the reversal pair, when they differ; otherwise the frontier endpoints)."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    inst = microgrid_sizing_problem()
    prob = _problem(inst)
    plans = microgrid_isocost_plans(budget=ISOCOST_BUDGET)
    Ag, bg = sample_scenarios(prob, EVAL_SCENARIOS, EVAL_SEED)
    IMG_DIR.mkdir(parents=True, exist_ok=True)

    h = res["frontier"]["headline"]
    pair = [h["realized_best"], h["brittleness_best"]]
    if pair[0] == pair[1]:
        names = list(plans)
        pair = [names[0], names[-1]]
    plt.figure(figsize=(7.0, 4.3))
    for name, (color, ls) in zip(pair, [("#1f77b4", "-"), ("#d62728", "--")]):
        x = plans[name]
        g = violation_tensor(prob, x, Ag, bg)
        S = np.maximum(g, 0.0).sum(axis=1)
        beta = float(np.maximum(g, 0.0).max(axis=0).sum())
        s_sorted = np.sort(S)
        cdf = np.arange(1, s_sorted.size + 1) / s_sorted.size
        eta = res["frontier"]["plans"][name]["eta_aggregated"]
        plt.plot(s_sorted, cdf, color=color, ls=ls, lw=2,
                 label=f"{name.replace('_', ' ')} (η={eta:.3f}, β={beta:.1f})")
        plt.axvline(beta, color=color, ls=":", lw=1, alpha=0.7)
    plt.xlabel("Total supply shortfall $S=\\sum_j (g_j)_+$ across the two critical periods (MW)")
    plt.ylabel("Empirical CDF  $\\widehat{F}_S$")
    plt.title("Iso-cost frontier: the shortfall distribution separates plans\n"
              "that capital cost cannot rank")
    plt.legend(loc="lower right", fontsize=9)
    plt.grid(alpha=0.3)
    plt.tight_layout()
    out = IMG_DIR / "microgrid_shortfall_cdf.png"
    plt.savefig(out, dpi=150)
    plt.close()
    print(f"  figure -> {out}")


def _print_panel(title: str, panel: Dict[str, Any]) -> None:
    print(f"\n  {title}")
    print(f"  {'plan':<18}{'cost':>6}{'ηwgt':>7}{'ηagg':>7}{'P(any)':>8}"
          f"{'brit':>7}{'γ':>6}{'feas':>6}{'viol%':>8}{'E[short]':>9}")
    order = sorted(panel["plans"], key=lambda k: -panel["plans"][k]["eta_aggregated"])
    for name in order:
        r = panel["plans"][name]
        print(f"  {name:<18}{r['cost']:6.1f}{r['eta_weighted']:7.3f}{r['eta_aggregated']:7.3f}"
              f"{r['p_violation_any_independent']:8.3f}{r['brittleness']:7.2f}"
              f"{r['gamma']:6.2f}{r['feasibility']:6d}"
              f"{100 * r['realized_violation_rate']:7.1f}%"
              f"{r['realized_expected_shortfall']:9.3f}")
    h = panel["headline"]
    print(f"    headline: eta_best={h['eta_best']}  brittleness_best={h['brittleness_best']}  "
          f"realized_best={h['realized_best']}")
    print(f"    Spearman vs realized: {h['spearman_vs_realized']}  "
          f"(cost constant: {h['cost_constant']})")


def _main() -> int:
    res = run()
    RESULTS_DIR.mkdir(exist_ok=True)
    (RESULTS_DIR / "case_microgrid.json").write_text(json.dumps(res, indent=2) + "\n")

    print("Microgrid sizing case study — iso-cost frontier (primary) + legacy panel:")
    print(f"  closed-form vs sampling max|Δ| = {res['closed_form_vs_sampling_max_abs_delta']}")
    _print_panel("ISO-COST FRONTIER (cost identical by construction)", res["frontier"])
    _print_panel("LEGACY COST-GRADED PLANS (the confound, made explicit)", res["legacy"])
    _figure(res)
    print(f"\n  results -> {RESULTS_DIR / 'case_microgrid.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
