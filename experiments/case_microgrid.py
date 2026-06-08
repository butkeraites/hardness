"""Closed-form microgrid-sizing case study (Track 1 of the application case study).

Scores the named capacity plans of ``hardness_fechado.microgrid_sizing_problem`` with the
EXACT closed-form η (weighted + aggregated), cross-checks the aggregated value against the
sampling estimator, runs the ``baselines/`` scorers (brittleness, NVDIC, RRF, feasibility),
and measures each plan's realized robustness by Monte-Carlo on an independent evaluation
seed. The headline is the η-vs-worst-case reversal a planner would care about:

    At ~equal cost, worst-case *brittleness* prefers the wind-only plan (smaller single
    worst case), but η prefers the *diversified* plan -- and the realized Monte-Carlo
    shortfall agrees with η (diversified is safer on average and more often), while NVDIC
    assigns both plans ~0 violation degree and cannot rank them at all.

Every number the paper cites is emitted here (results/case_microgrid.json) and the
supply-shortfall CDF figure is written to the paper's img/ directory. Deterministic given
the seeds below.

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
from experiments.sampler import sample_scenarios, violation_tensor
from hardness_com_sampling import compute_hardness_from_violations
from hardness_fechado import microgrid_sizing_problem

RESULTS_DIR = Path(__file__).resolve().parent / "results"
IMG_DIR = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "img"

XCHECK_SEED = 20260607      # closed-form vs sampling cross-check
XCHECK_SCENARIOS = 200_000
EVAL_SEED = 99_991          # independent realized-robustness ground truth
EVAL_SCENARIOS = 200_000
RD = 6                      # decimal rounding for cross-architecture stability


def _problem(inst: Dict[str, Any]) -> Problem:
    return Problem(lb_A=inst["lb_A"], ub_A=inst["ub_A"], lb_b=inst["lb_b"], ub_b=inst["ub_b"])


def run(xcheck_scenarios: int = XCHECK_SCENARIOS, eval_scenarios: int = EVAL_SCENARIOS,
        xcheck_seed: int = XCHECK_SEED, eval_seed: int = EVAL_SEED) -> Dict[str, Any]:
    inst = microgrid_sizing_problem()
    calc, cost, plans = inst["calc"], inst["cost"], inst["plans"]
    prob = _problem(inst)

    Ax, bx = sample_scenarios(prob, xcheck_scenarios, xcheck_seed)   # cross-check sample
    Ag, bg = sample_scenarios(prob, eval_scenarios, eval_seed)       # ground-truth sample

    rows: Dict[str, Dict[str, Any]] = {}
    xcheck_max_delta = 0.0
    for name, x in plans.items():
        eta_w = calc.hardness(x, mode="weighted")["eta"]
        eta_a = calc.hardness(x, mode="aggregated")["eta"]
        gx = violation_tensor(prob, x, Ax, bx)
        eta_smp = float(compute_hardness_from_violations(gx)["hardness"][0])
        xcheck_max_delta = max(xcheck_max_delta, abs(eta_a - eta_smp))

        sc = score(prob, x, ["brittleness", "nvdic", "rrf", "feasibility"])
        gg = violation_tensor(prob, x, Ag, bg)
        viol_rate = float((gg > 0.0).any(axis=1).mean())
        exp_shortfall = float(np.maximum(gg, 0.0).sum(axis=1).mean())

        rows[name] = dict(
            capacity_MW=dict(zip(inst["var_names"], [float(v) for v in x])),
            cost=round(float(cost @ x), RD),
            eta_weighted=round(eta_w, RD),
            eta_aggregated=round(eta_a, RD),
            eta_sampling=round(eta_smp, RD),
            brittleness=round(float(sc["brittleness"]["value"]), RD),
            nvdic=round(float(sc["nvdic"]["value"]), RD),
            rrf=round(float(sc["rrf"]["value"]), RD),
            feasibility=int(sc["feasibility"]["value"]),
            realized_violation_rate=round(viol_rate, RD),
            realized_expected_shortfall=round(exp_shortfall, RD),
        )

    # --- headline computed from the data, not hard-coded ---
    feas = {n: r for n, r in rows.items() if r["feasibility"] >= 1}
    names = list(rows)
    eta = np.array([rows[n]["eta_aggregated"] for n in names])
    brit = np.array([rows[n]["brittleness"] for n in names])
    short = np.array([rows[n]["realized_expected_shortfall"] for n in names])

    eta_best = max(feas, key=lambda n: feas[n]["eta_aggregated"])
    brit_best = min(feas, key=lambda n: feas[n]["brittleness"])      # lower beta = "more robust"
    realized_best = min(feas, key=lambda n: feas[n]["realized_expected_shortfall"])

    # robustness direction: higher eta, lower brittleness, lower shortfall
    rho_eta = float(spearmanr(eta, -short).statistic)
    rho_brit = float(spearmanr(-brit, -short).statistic)

    headline = dict(
        claim="eta's ranking matches realized robustness exactly; worst-case brittleness "
              "inverts the top; NVDIC ranks none of the feasible plans",
        eta_best=eta_best, brittleness_best=brit_best, realized_best=realized_best,
        eta_matches_realized=bool(eta_best == realized_best),
        brittleness_mismatches_realized=bool(brit_best != realized_best),
        spearman_eta_vs_realized=round(rho_eta, RD),
        spearman_brittleness_vs_realized=round(rho_brit, RD),
        nvdic_all_zero_feasible=bool(all(feas[n]["nvdic"] == 0.0 for n in feas)),
        # the sharpest single reversal: realized-best (diversified) vs brittleness-best
        reversal=dict(
            realized_best=realized_best, brittleness_best=brit_best,
            brittleness_realized_best=feas[realized_best]["brittleness"],
            brittleness_brittleness_best=feas[brit_best]["brittleness"],
            eta_realized_best=feas[realized_best]["eta_aggregated"],
            eta_brittleness_best=feas[brit_best]["eta_aggregated"],
            shortfall_realized_best=feas[realized_best]["realized_expected_shortfall"],
            shortfall_brittleness_best=feas[brit_best]["realized_expected_shortfall"],
        ),
    )

    return dict(
        config=dict(xcheck_seed=xcheck_seed, xcheck_scenarios=xcheck_scenarios,
                    eval_seed=eval_seed, eval_scenarios=eval_scenarios,
                    periods=[p["name"] for p in inst["periods"]]),
        closed_form_vs_sampling_max_abs_delta=round(xcheck_max_delta, RD),
        plans=rows,
        headline=headline,
    )


def _figure(res: Dict[str, Any]) -> None:
    """Empirical CDF of the per-scenario total supply shortfall S = sum_j (g_j)_+ for the
    diversified vs wind-only plans, with each plan's worst-case beta (= sum_j beta_j)."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    inst = microgrid_sizing_problem()
    prob = _problem(inst)
    Ag, bg = sample_scenarios(prob, EVAL_SCENARIOS, EVAL_SEED)
    IMG_DIR.mkdir(parents=True, exist_ok=True)

    # plot the exact reversal pair: realized-best (η picks it) vs brittleness-best
    rv = res["headline"]["reversal"]
    plt.figure(figsize=(7.0, 4.3))
    styles = {rv["realized_best"]: ("#1f77b4", "-"), rv["brittleness_best"]: ("#d62728", "--")}
    for name, (color, ls) in styles.items():
        x = inst["plans"][name]
        g = violation_tensor(prob, x, Ag, bg)
        S = np.maximum(g, 0.0).sum(axis=1)
        beta = float(np.maximum(g, 0.0).max(axis=0).sum())  # sum_j beta_j (worst case)
        s_sorted = np.sort(S)
        cdf = np.arange(1, s_sorted.size + 1) / s_sorted.size
        eta = res["plans"][name]["eta_aggregated"]
        plt.plot(s_sorted, cdf, color=color, ls=ls, lw=2,
                 label=f"{name.replace('_', ' ')} (η={eta:.3f}, β={beta:.1f})")
        plt.axvline(beta, color=color, ls=":", lw=1, alpha=0.7)

    plt.xlabel("Total supply shortfall $S=\\sum_j (g_j)_+$ across the two critical periods (MW)")
    plt.ylabel("Empirical CDF  $\\widehat{F}_S$")
    plt.title("Diversification reshapes the shortfall distribution\n"
              "(η rewards the lighter bulk; worst-case β fixates on the longer tail)")
    plt.legend(loc="lower right", fontsize=9)
    plt.grid(alpha=0.3)
    plt.tight_layout()
    out = IMG_DIR / "microgrid_shortfall_cdf.png"
    plt.savefig(out, dpi=150)
    plt.close()
    print(f"  figure -> {out}")


def _main() -> int:
    res = run()
    RESULTS_DIR.mkdir(exist_ok=True)
    (RESULTS_DIR / "case_microgrid.json").write_text(json.dumps(res, indent=2) + "\n")

    print("Microgrid sizing case study (closed-form η, ranked by aggregated η):\n")
    print(f"  closed-form vs sampling max|Δ| = {res['closed_form_vs_sampling_max_abs_delta']}")
    print(f"  {'plan':<12}{'cost':>6}{'ηwgt':>7}{'ηagg':>7}{'ηsmp':>7}"
          f"{'brit':>7}{'nvdic':>7}{'feas':>6}{'viol%':>8}{'E[short]':>9}")
    order = sorted(res["plans"], key=lambda k: -res["plans"][k]["eta_aggregated"])
    for name in order:
        r = res["plans"][name]
        print(f"  {name:<12}{r['cost']:6.1f}{r['eta_weighted']:7.3f}{r['eta_aggregated']:7.3f}"
              f"{r['eta_sampling']:7.3f}{r['brittleness']:7.2f}{r['nvdic']:7.2f}"
              f"{r['feasibility']:6d}{100*r['realized_violation_rate']:7.1f}%"
              f"{r['realized_expected_shortfall']:9.3f}")

    h = res["headline"]
    rv = h["reversal"]
    print("\n  Headline (the decision η changes):")
    print(f"    η ranks {h['eta_best']} #1; realized robustness agrees "
          f"(Spearman η~realized = {h['spearman_eta_vs_realized']:.3f})")
    print(f"    worst-case brittleness ranks {h['brittleness_best']} #1 instead "
          f"(Spearman brittleness~realized = {h['spearman_brittleness_vs_realized']:.3f})")
    print(f"    yet {rv['realized_best']} is safer than {rv['brittleness_best']}: "
          f"E[shortfall] {rv['shortfall_realized_best']:.3f} < {rv['shortfall_brittleness_best']:.3f}, "
          f"despite larger β ({rv['brittleness_realized_best']:.2f} > {rv['brittleness_brittleness_best']:.2f})")
    print(f"    NVDIC ranks none of the feasible plans (all 0): {h['nvdic_all_zero_feasible']}")

    _figure(res)
    print(f"\n  results -> {RESULTS_DIR / 'case_microgrid.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
