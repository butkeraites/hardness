"""H1 — non-redundancy / divergence (backlog E6-S01).

Applies the decision rule in force in experiments/ANALYSIS_PLAN.md (statistical specification,
revision R1): eta is NON-REDUNDANT with a baseline M iff an exact one-sided sign test over the
grid CELLS rejects "median tau_b(eta_w, M) >= 0.95", with Holm across the six baselines at 5 %.
The decision is repeated at the thresholds 0.90 and 0.99, as the plan asks.

The plan's original rule (``earlier_criterion`` in the JSON: (a) Holm-adjusted upper end of the
bootstrap CI below 0.95 and (b) top-1 disagreement >= 10 %) is kept for the record only.

Three definitions the plan leaves open, fixed before the 2026-12-27 re-run:
- TIES. Scores within the study-wide tolerance (baselines/tolerance.py) are tied. Every tau and
  every top-1 set goes through ``_stats``.
- TOP-1 DISAGREEMENT. The sets of tied-best solutions are DISJOINT: sharing a best solution is
  not disagreeing. ``not_identical`` (the sets differ at all) is reported as the upper bound.
- CONSTANT BASELINE. It cannot rank the pool: excluded from the tau summary and counted in
  ``nonranking_fraction`` (as in H4). The former convention (tau := 1) is reported alongside.

CIs resample grid CELLS (the plan's R1 specification), not instances; the instance-level CI
of the earlier version is kept in the JSON for comparison. A material reversal is the plan's:
more than 1 % of the in-pool range of beta and more than 0.01 in eta.

Run: python experiments/h1_divergence.py   (writes results/ and prints the decision).
Candidate pools are cached (experiments/pools.py); without the cache a CBC/HiGHS run is needed.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))  # run as a plain script from anywhere
from baselines import Problem, score
from baselines.feasibility import feasibility
from baselines.tolerance import SOLVER_TOL
from experiments import _stats, pools
from experiments.generate import _solve_max, generate_grid
from experiments.ground_truth import ground_truth

RESULTS_DIR = Path(__file__).resolve().parent / "results"

# Analysis-plan constants (ANALYSIS_PLAN.md; thresholds fixed before the run).
L_LEVELS = 9          # protection-level CBC solves nominal -> worst-case
R_RANDOM = 15         # random box points
MIN_CANDIDATES = 6    # drop instances with fewer distinct feasible candidates
TAU_REDUNDANT = 0.95  # eta redundant w.r.t. M iff median tau_b >= this
TOP1_FLOOR = 0.10     # "non-trivial fraction" of top-1 disagreements
ALPHA = 0.05          # family-wise level (Holm)
N_BOOT = 5000
TARGETS = ["nvdic", "chance", "bw", "rrf", "feasibility", "brittleness"]
EXTRA = ["nvdic_lex", "eta_aggregated"]   # Cheng's full (center, halfwidth) order; cross-check


def _candidate_solutions(problem: Problem, c: np.ndarray, kind: str, seed: int) -> List[List[float]]:
    """Protection-level spectrum (CBC) + random-objective feasible vertices; deduplicated,
    weakly-feasible only. See ANALYSIS_PLAN.md (amended) for the protocol."""
    rng = np.random.default_rng(seed)
    U = 1.0 if kind == "binary" else 10.0
    cat = {"continuous": "Continuous", "integer": "Integer", "binary": "Binary"}[kind]
    A_mid = 0.5 * (problem.lb_A + problem.ub_A)
    b_mid = 0.5 * (problem.lb_b + problem.ub_b)

    raw: List[np.ndarray] = []
    for gamma in np.linspace(0.0, 1.0, L_LEVELS):          # nominal (0) -> Soyster worst case (1)
        A_g = (1 - gamma) * A_mid + gamma * problem.ub_A
        b_g = (1 - gamma) * b_mid + gamma * problem.lb_b
        x = _solve_max(c, A_g, b_g, U, cat)
        if x is not None:
            raw.append(x)
    for _ in range(R_RANDOM):                              # feasible vertices via random objectives
        d = rng.normal(size=problem.n)
        x = _solve_max(d, A_mid, b_mid, U, cat)            # nominal-feasible => weakly feasible
        if x is not None:
            raw.append(x)

    seen, kept = set(), []
    for x in raw:
        x = np.asarray(x, dtype=float).reshape(-1)
        key = tuple(np.round(x, 6))
        if key in seen:
            continue
        if feasibility(problem, x)["label"] == "infeasible":   # keep only at-least-weakly-feasible
            continue
        seen.add(key)
        kept.append(x.tolist())
    return kept


def grid_pools(widths: Sequence[float], per_cell: int, n: int, m: int, master_seed: int,
               infeasible: bool = False) -> List[Dict[str, Any]]:
    """The candidate pools of a design grid, one row per instance (H1/H2/H3 share a grid;
    H4 adds widths and the nominally infeasible stratum). Cached per solver."""
    name = f"grid_n{n}_m{m}_s{master_seed}_c{per_cell}_w" + "-".join(f"{w:g}" for w in widths)
    name += "_inf" if infeasible else ""
    state: Dict[str, Any] = {}

    def build(idx: int):
        def fn() -> Dict[str, Any]:
            if "grid" not in state:
                state["grid"] = [g for g in generate_grid(master_seed=master_seed, n=n, m=m,
                                                          widths=widths, per_cell=per_cell)
                                 if "case_study" not in g["meta"]]
            inst = state["grid"][idx]
            prob, meta = Problem.from_schema(inst["problem"]), inst["meta"]
            c = np.array(meta["objective"], dtype=float)
            row = {"problem": inst["problem"], "meta": meta,
                   "feasible": _candidate_solutions(prob, c, meta["kind"], master_seed + idx)}
            if infeasible:
                from experiments.h4_head_to_head import _infeasible_candidates
                row["infeasible"] = _infeasible_candidates(prob, c, meta["kind"],
                                                           seed=master_seed + idx)
            return row
        return fn

    count = 4 * len(widths) * per_cell            # 2 kinds x 2 modes x widths x per_cell
    return pools.cached(name, [(str(i), build(i)) for i in range(count)])


def cell_of(meta: Dict[str, Any]) -> str:
    return f"{meta['kind']}|{meta['mode']}|{meta['width']}"


def _robustness_scores(problem: Problem, solutions: List[List[float]]) -> Dict[str, np.ndarray]:
    """Per-solution robustness, sign-aligned so higher == more robust for every measure."""
    spec = {"eta_weighted": ("hardness_weighted", 1.0), "eta_aggregated": ("hardness_aggregated", 1.0),
            "brittleness": ("brittleness", -1.0), "feasibility": ("feasibility", 1.0),
            "nvdic": ("nvdic", -1.0), "rrf": ("rrf", 1.0), "chance": ("chance", -1.0),
            "bw": ("bw", 1.0)}
    res = [score(problem, x, [reg for reg, _ in spec.values()]) for x in solutions]
    out = {k: np.array([sgn * r[reg]["value"] for r in res]) for k, (reg, sgn) in spec.items()}
    out["nvdic_lex"] = _stats.lexicographic(
        out["nvdic"], [-r["nvdic"]["total_nvdic_width"] for r in res], problem.tol)
    return out


def _best_reversal(eta: np.ndarray, brit_robustness: np.ndarray):
    """The most pronounced *material* pairwise reversal between eta and brittleness within one
    instance: a pair where brittleness strictly prefers one solution (smaller worst case) but eta
    strictly prefers the other, beyond the plan's margins (1 % of the in-pool range of beta and 0.01
    in eta). Pronounced = largest product of the two absolute differences, so that pools can be
    compared. Returns (margin, i_beta_better, j_eta_better) or None."""
    beta = -brit_robustness                       # actual brittleness (lower = better worst case)
    n = len(eta)
    if n < 2:
        return None
    margin_beta = _stats.EPS_REL * float(beta.max() - beta.min())
    best = None
    for i in range(n):
        for j in range(n):
            if beta[j] - beta[i] > margin_beta and eta[j] - eta[i] > _stats.EPS_ETA:
                margin = float((beta[j] - beta[i]) * (eta[j] - eta[i]))
                if best is None or margin > best[0]:
                    best = (margin, i, j)
    return best


def decide(per_instance: List[Dict[str, Any]], alpha: float = ALPHA) -> Dict[str, Any]:
    """Summaries + the plan's R1 decision for every baseline (cell sign test, Holm), from per-instance
    rows ``{"cell", "tau": {...}, "disjoint": {...}, "not_identical": {...}}``."""
    n = len(per_instance)
    summary: Dict[str, Any] = {}
    boots: Dict[str, np.ndarray] = {}          # cells resampled (the plan's R1 specification)
    boots_inst: Dict[str, np.ndarray] = {}     # instances resampled (the plan's original text)
    for col in TARGETS + EXTRA:
        rankable = [(r["tau"][col], r["cell"]) for r in per_instance if r["tau"][col] is not None]
        block: Dict[str, Any] = {
            "n_rankable": len(rankable), "nonranking_fraction": 1.0 - len(rankable) / n,
            "top1_disagreement_rate": float(np.mean([r["disjoint"][col] for r in per_instance])),
            "top1_sets_not_identical_rate": float(np.mean([r["not_identical"][col]
                                                           for r in per_instance])),
            "median_tau_b_if_constant_scored_as_1": float(np.median(
                [1.0 if r["tau"][col] is None else r["tau"][col] for r in per_instance])),
        }
        if len(rankable) >= 5:
            vals, cells = map(list, zip(*rankable))
            s, boot = _stats.cluster_bootstrap_median(vals, cells, n_boot=N_BOOT, alpha=alpha)
            inst, boot_inst = _stats.cluster_bootstrap_median(vals, range(len(vals)), n_boot=N_BOOT,
                                                      alpha=alpha)
            s["ci_instance_level"] = [inst["ci_lower"], inst["ci_upper"]]
            s["frac_below_0.95"] = float(np.mean(np.array(vals) < TAU_REDUNDANT))
            cm = _stats.per_cell_medians(vals, cells)
            s["sign_test_cells"] = {f"{t0:.2f}": _stats.sign_test_redundancy(cm, t0)
                                    for t0 in _stats.TAU0_SENSITIVITY}
            block["kendall_tau_b"] = s
            if col in TARGETS:
                boots[col], boots_inst[col] = boot, boot_inst
        else:
            block["kendall_tau_b"] = None
        summary[col] = block

    holm = _stats.holm_upper(boots, TAU_REDUNDANT, alpha)
    holm_inst = _stats.holm_upper(boots_inst, TAU_REDUNDANT, alpha)

    def usable(t: str) -> bool:                # M constant on >= half the pools cannot be compared
        return summary[t]["nonranking_fraction"] < 0.5 and t in boots
    signs = {t: summary[t]["kendall_tau_b"]["sign_test_cells"] for t in TARGETS if usable(t)}
    rejected = {k: _stats.holm({t: signs[t][k]["p_value"] if t in signs else 1.0 for t in TARGETS},
                               alpha)
                for k in (f"{t0:.2f}" for t0 in _stats.TAU0_SENSITIVITY)}
    main_t0 = f"{TAU_REDUNDANT:.2f}"

    decisions = {}
    for t in TARGETS:
        s, rate = summary[t], summary[t]["top1_disagreement_rate"]
        evaluable = usable(t)
        cond_a, cond_b = bool(evaluable and holm[t]["met"]), bool(rate >= TOP1_FLOOR)
        decisions[t] = {
            "evaluable": bool(evaluable),
            "n_cells": signs[t][main_t0]["n_cells"] if evaluable else None,
            "n_cells_below": signs[t][main_t0]["n_below"] if evaluable else None,
            "sign_test_p": signs[t][main_t0]["p_value"] if evaluable else None,
            "non_redundant": rejected[main_t0][t],
            "non_redundant_by_tau0": {k: r[t] for k, r in rejected.items()},
            "earlier_criterion": {
                "condition_a_tau": cond_a,
                "ci_upper_holm": holm[t]["ci_upper_holm"] if t in holm else None,
                "condition_a_tau_instance_bootstrap": bool(evaluable and holm_inst[t]["met"]),
                "ci_upper_holm_instance_bootstrap":
                    holm_inst[t]["ci_upper_holm"] if t in holm_inst else None,
                "condition_b_top1": cond_b,
                "supported": bool(cond_a and cond_b)},
        }
    return {"n_scored": n, "summary": summary, "decisions": decisions,
            "fraction_pools_eta_constant": float(np.mean([r["eta_constant"] for r in per_instance]))}


def compare_pool(scores: Dict[str, np.ndarray], cell: str, tol: float) -> Dict[str, Any]:
    eta = scores["eta_weighted"]
    row: Dict[str, Any] = {"cell": cell, "eta_constant": _stats.is_constant(eta, tol), "tau": {}, "disjoint": {}, "not_identical": {}}
    for col in TARGETS + EXTRA:
        # a pool where eta itself is constant carries no order to compare: tau = None for all
        row["tau"][col] = _stats.tau_b(eta, scores[col], tol)
        row["disjoint"][col], row["not_identical"][col] = _stats.top_disagreement(
            eta, scores[col], tol)
    return row


def run_h1(per_cell: int = 30, n: int = 5, m: int = 4, master_seed: int = 20260605,
           gt_subset: int = 40, tol: float = SOLVER_TOL) -> Dict[str, Any]:
    grid = grid_pools((0.05, 0.20), per_cell, n, m, master_seed)
    full: List[Dict[str, Any]] = []
    weak_only: List[Dict[str, Any]] = []     # exploratory: strongly feasible candidates removed
    material_rev: List[bool] = []
    reversals: List[Dict[str, Any]] = []
    eta_vs_gt: List[float] = []
    n_with_strong = 0

    for idx, inst in enumerate(grid):
        prob = Problem.from_schema(inst["problem"])
        prob.tol = tol
        sols, meta = inst["feasible"], inst["meta"]
        if len(sols) < MIN_CANDIDATES:
            continue
        scores = _robustness_scores(prob, sols)
        full.append(compare_pool(scores, cell_of(meta), tol))
        weak = np.flatnonzero(scores["feasibility"] < 2)
        n_with_strong += int(weak.size < len(sols))
        if weak.size >= MIN_CANDIDATES:
            weak_only.append(compare_pool({k: v[weak] for k, v in scores.items()},
                                          cell_of(meta), tol))
        rev = _best_reversal(scores["eta_weighted"], scores["brittleness"])
        material_rev.append(rev is not None)
        if rev is not None:
            margin, i, j = rev
            side = lambda k: {"x": sols[k], "beta": round(float(-scores["brittleness"][k]), 4),
                              "eta": round(float(scores["eta_weighted"][k]), 4)}
            reversals.append({"_margin": margin, "_inst": inst, "instance": idx,
                              "kind": meta["kind"], "mode": meta["mode"], "width": meta["width"],
                              "brittleness_prefers": side(i), "hardness_prefers": side(j)})
        if idx < gt_subset:
            vr = [ground_truth(prob, x, n_scenarios=3000, seed=7, n_boot=1)["violation_rate"]
                  for x in sols]
            t = _stats.tau_b(scores["eta_weighted"], -np.array(vr), tol)
            if t is not None:
                eta_vs_gt.append(t)

    reversals = sorted(reversals, key=lambda e: e["_margin"], reverse=True)[:6]
    if reversals:                       # independent Monte-Carlo check of the best reversal
        prob = Problem.from_schema(reversals[0]["_inst"]["problem"])
        for side in ("brittleness_prefers", "hardness_prefers"):
            gt = ground_truth(prob, reversals[0][side]["x"], n_scenarios=20_000, seed=11, n_boot=200)
            reversals[0][side]["realized_violation_rate"] = round(gt["violation_rate"], 4)
            reversals[0][side]["realized_mean_violation"] = round(gt["mean_violation"], 4)
    for e in reversals:
        e.pop("_margin"); e.pop("_inst")

    main = decide(full)
    validity: Dict[str, Any] = {"n": len(eta_vs_gt), "median_kendall_tau_b": None}
    if eta_vs_gt:
        v, _ = _stats.cluster_bootstrap_median(eta_vs_gt, range(len(eta_vs_gt)), n_boot=N_BOOT)
        validity = {"n": v["n"], "median_kendall_tau_b": v["median"],
                    "ci_lower": v["ci_lower"], "ci_upper": v["ci_upper"]}
    return {
        "config": {"per_cell": per_cell, "n": n, "m": m, "master_seed": master_seed,
                   "n_grid_instances": len(grid), "n_dropped_lt6_candidates": len(grid) - len(full),
                   "n_scored": len(full), "analysis_plan_commit": "262ac0c",
                   "tolerance": tol, "solver": grid[0]["solver"]},
        "summary": main["summary"],
        "decisions": main["decisions"],
        "fraction_pools_eta_constant": main["fraction_pools_eta_constant"],
        "headline_non_redundant_with_brittleness": main["decisions"]["brittleness"]["non_redundant"],
        "fraction_pools_with_strongly_feasible_candidate": n_with_strong / len(full),
        "exploratory_without_strongly_feasible": decide(weak_only) if weak_only else None,
        "material_reversal_rate_vs_brittleness": float(np.mean(material_rev)),
        "validity_eta_vs_realized_robustness": validity,
        "note_top1": ("Both eta and brittleness attain their optimum exactly on the strongly feasible "
                      "candidates (eta = 1 iff beta = 0), so whenever a pool contains one the two "
                      "share their best solutions. "
                      " See fraction_pools_with_strongly_feasible_candidate."),
        "examples_material_reversals_vs_brittleness": reversals,
        "_raw_tau": {c: [r["tau"][c] for r in full if r["tau"][c] is not None]
                     for c in TARGETS + EXTRA},
    }


SENSITIVITY_GRIDS = [(20260605, 5, 4), (444, 6, 4), (555, 4, 4), (111, 4, 3), (222, 5, 3), (333, 6, 3)]


def sensitivity(per_cell: int = 15, tol: float = SOLVER_TOL) -> List[Dict[str, Any]]:
    """H1 across instance sizes/seeds."""
    rows = []
    for seed, n, m in SENSITIVITY_GRIDS:
        r = run_h1(per_cell=per_cell, n=n, m=m, master_seed=seed, gt_subset=0, tol=tol)
        d, s = r["decisions"], r["summary"]
        b = s["brittleness"]["kendall_tau_b"]
        rows.append({"n": n, "m": m, "seed": seed, "n_scored": r["config"]["n_scored"],
                     "brittleness_median_tau_b": round(b["median"], 3),
                     "brittleness_ci": [round(b["ci_lower"], 3), round(b["ci_upper"], 3)],
                     "brittleness_sign_test_p": d["brittleness"]["sign_test_p"],
                     "non_redundant": [t for t in TARGETS if d[t]["non_redundant"]],
                     "brittleness_top1_disagreement": s["brittleness"]["top1_disagreement_rate"],
                     "nvdic_nonranking_fraction": s["nvdic"]["nonranking_fraction"]})
    return rows


def _write_outputs(res: Dict[str, Any], suffix: str = "") -> None:
    RESULTS_DIR.mkdir(exist_ok=True)
    raw_tau = res.pop("_raw_tau")
    (RESULTS_DIR / f"h1_divergence{suffix}.json").write_text(json.dumps(res, indent=2) + "\n")
    if suffix:
        return
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except ImportError as exc:  # matplotlib optional
        print(f"(figure skipped: {exc})")
        return
    labels = [k for k in raw_tau if raw_tau[k]]
    fig, ax = plt.subplots(figsize=(7, 4))
    ax.boxplot([raw_tau[k] for k in labels], tick_labels=labels, showmeans=True)
    ax.axhline(TAU_REDUNDANT, ls="--", color="crimson", label=f"redundancy threshold {TAU_REDUNDANT}")
    ax.set_ylabel("Kendall $\\tau_b$ vs $\\eta_{weighted}$ (per rankable instance)")
    ax.set_title("H1 — rank divergence of hardness from each baseline that ranks")
    ax.tick_params(axis="x", labelsize=8)
    ax.legend(loc="lower left")
    fig.tight_layout()
    fig.savefig(RESULTS_DIR / "h1_tau_distribution.png", dpi=130)
    plt.close(fig)


def _print(title: str, block: Dict[str, Any]) -> None:
    print(f"{title} (n={block['n_scored']})")
    for col, s in block["summary"].items():
        k, d = s["kendall_tau_b"], block["decisions"].get(col, {})
        tau = "   cannot rank    " if k is None else (
            f"{k['median']:.3f} [{k['ci_lower']:.3f},{k['ci_upper']:.3f}]")
        print(f"  {col:<15}{tau}  non-ranking {s['nonranking_fraction']:4.0%}  "
              f"top-1 {s['top1_disagreement_rate']:5.1%} (<= {s['top1_sets_not_identical_rate']:.1%})"
              + (f"  cells below {d['n_cells_below']}/{d['n_cells']} p={d['sign_test_p']} -> {d['non_redundant_by_tau0']}" if d else ""))


def _main() -> int:
    from experiments.solver import solver_name
    res = run_h1()
    res["sensitivity_eta_vs_brittleness"] = sensitivity()
    _print("H1, analysis-plan rule R1 (cell sign test, Holm)",
           {"n_scored": res["config"]["n_scored"], **res})
    if res["exploratory_without_strongly_feasible"]:
        _print("Exploratory: strongly feasible candidates removed",
               res["exploratory_without_strongly_feasible"])
    print(f"  pools with a strongly feasible candidate: "
          f"{res['fraction_pools_with_strongly_feasible_candidate']:.1%}; material reversals vs "
          f"brittleness: {res['material_reversal_rate_vs_brittleness']:.0%}")
    print(f"  validity: {res['validity_eta_vs_realized_robustness']}")
    print(f"  HEADLINE (non-redundant with brittleness): {res['headline_non_redundant_with_brittleness']}")
    _write_outputs(res, "" if solver_name() == "cbc" else f"_{solver_name()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
