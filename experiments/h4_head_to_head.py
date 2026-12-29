"""H4 — head-to-head validity: every measure vs the Monte-Carlo ground truth (R1).

The decisive experiment the referee asked for (Major 6, Q3): for EVERY measure
(eta_weighted, eta_aggregated, and all baselines incl. the new gamma protection level),
the per-instance Kendall tau_b between the measure's ranking and the realized-robustness
ranking, side by side — under the uniform reference measure AND under each misspecified
evaluation distribution (sampler.EVAL_DISTS; referee Major 3, Q2). Low tau_b against a
*baseline* shows divergence; only tau_b against the *ground truth* shows who ranks better.

Methodology fixes vs the original H1 (Major 6(ii)-(iv), via experiments/_stats.py):
cluster bootstrap over grid cells, an exact binomial sign test for the redundancy
decision (Holm-corrected, thresholds stressed at 0.90/0.95/0.99), and the formal
material-reversal definition. Candidate pools now INCLUDE a nominally-infeasible
stratum (labels kept) so Proposition 3's mu_j > 0 branch is exercised (Minor 4).

Honest-reporting rules (fixed in ANALYSIS_PLAN.md before this run):
- the (uniform, mean_violation) column for eta_aggregated is flagged "by construction"
  (the oracle is the numerator E[S] of eta_agg = 1 - E[S]/B under the reference measure);
- a measure that is constant on a pool is *unrankable* there: it is excluded from its
  own tau summaries and reported in the nonranking fraction instead of being scored as
  agreement — degeneracy is not divergence (Major 7 scope fix);
- the full matrix is reported whatever it shows; the paper's claim is calibration +
  within-class resolution + measured degradation, not dominance.

Run: python experiments/h4_head_to_head.py            (full campaign, CBC-bound)
     python experiments/h4_head_to_head.py --smoke    (2 per cell, reduced scenarios)
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem, score  # noqa: E402
from baselines.feasibility import feasibility  # noqa: E402
from experiments import _stats  # noqa: E402
from baselines.tolerance import SOLVER_TOL  # noqa: E402
from experiments.generate import _solve_max  # noqa: E402
from experiments.h1_divergence import MIN_CANDIDATES, cell_of, grid_pools  # noqa: E402
from experiments.sampler import EVAL_DISTS, dist_seed, sample_scenarios_dist  # noqa: E402

RESULTS_DIR = Path(__file__).resolve().parent / "results"

# Sign-aligned measure set (higher == more robust after alignment).
MEASURES: Dict[str, Tuple[str, float]] = {
    # column -> (registry name, sign)
    "eta_weighted": ("hardness_weighted", +1.0),
    "eta_aggregated": ("hardness_aggregated", +1.0),
    "brittleness": ("brittleness", -1.0),
    "nvdic": ("nvdic", -1.0),
    "nvdic_lex": ("nvdic", -1.0),    # Cheng's full guideline: center, then halfwidth
    "rrf": ("rrf", +1.0),
    "chance": ("chance", -1.0),
    "bw": ("bw", +1.0),
    "feasibility": ("feasibility", +1.0),
    "gamma": ("gamma", +1.0),
}
BASELINE_TARGETS = ["brittleness", "nvdic", "rrf", "chance", "bw", "feasibility", "gamma"]
# R4 Claim 6 (amendment 2026-06-11): terceiro oraculo, a magnitude NORMALIZADA realizada
# E_Q[S]/B_x (B_x = soma das brittleness, livre de medida) — o alvo natural de uma medida
# de severidade normalizada. Politica de flags em config["by_construction_flags"].
GT_METRICS = ("violation_rate", "mean_violation", "normalized_violation")

N_GT_SCENARIOS = 20_000
GT_SEED_BASE = 20260610      # registered in REPRODUCE.md (R1)
N_INFEASIBLE = 4             # deliberately-included nominally-infeasible stratum size


def _scores_all(problem: Problem, solutions: List[List[float]]) -> Dict[str, np.ndarray]:
    cols: Dict[str, List[float]] = {k: [] for k in MEASURES}
    names = sorted({reg for reg, _ in MEASURES.values()})
    widths: List[float] = []
    for x in solutions:
        r = score(problem, x, names)
        for col, (reg, sign) in MEASURES.items():
            cols[col].append(sign * r[reg]["value"])
        widths.append(-r["nvdic"]["total_nvdic_width"])
    out = {k: np.array(v) for k, v in cols.items()}
    out["nvdic_lex"] = _stats.lexicographic(out["nvdic"], widths, problem.tol)
    return out


def _infeasible_candidates(problem: Problem, c: np.ndarray, kind: str, seed: int,
                           want: int = N_INFEASIBLE) -> List[List[float]]:
    """Nominally-infeasible candidates: optimize against a RELAXED box (most favorable
    coefficients, loosened rhs) so the optimum typically violates the true nominal
    problem; keep only those whose feasibility label is 'infeasible'."""
    rng = np.random.default_rng(seed + 777)
    U = 1.0 if kind == "binary" else 10.0
    cat = {"continuous": "Continuous", "integer": "Integer", "binary": "Binary"}[kind]
    b_rel = problem.ub_b + 0.1 * np.abs(problem.ub_b) + 1.0
    kept: List[List[float]] = []
    seen = set()
    objectives = [c] + [rng.normal(size=problem.n) for _ in range(3 * want)]
    for d in objectives:
        if len(kept) >= want:
            break
        x = _solve_max(np.asarray(d, dtype=float), problem.lb_A, b_rel, U, cat)
        if x is None:
            continue
        x = np.asarray(x, dtype=float).reshape(-1)
        key = tuple(np.round(x, 6))
        if key in seen:
            continue
        seen.add(key)
        if feasibility(problem, x)["label"] == "infeasible":
            kept.append(x.tolist())
    return kept


def _gt_pool_metrics(problem: Problem, solutions: List[List[float]],
                     A: np.ndarray, b: np.ndarray
                     ) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Realized violation rate, mean magnitude, and NORMALIZED mean magnitude
    (E_Q[S]/B_x; R4 Claim 6) for every solution on ONE shared scenario set (drawn once
    per instance x distribution — comparisons use identical scenarios).

    B_x = sum_j max(sup g_j, 0) e livre de medida (Problem.violation_bounds). Convencao
    B_x = 0 -> norm = 0: cenarios dentro do box garantem mag = 0 nesse caso (0/0 := 0);
    norm em [0, 1]."""
    X = np.asarray(solutions, dtype=float)                       # (S, n)
    viol = np.einsum("kmn,sn->skm", A, X, optimize=True) - b[None, :, :]   # (S, N, m)
    row_tol = np.array([problem.row_tol(x) for x in X])[:, None, :]
    viol[np.abs(viol) <= row_tol] = 0.0            # residuo do solver nao e violacao
    rate = (viol > 0.0).any(axis=2).mean(axis=1)                 # (S,)
    mag = np.maximum(viol, 0.0).sum(axis=2).mean(axis=1)         # (S,)
    B = np.array([float(np.maximum(problem.violation_bounds(x)[1], 0.0).sum())
                  for x in X])                                   # (S,)
    norm = np.divide(mag, B, out=np.zeros_like(mag), where=B > 0.0)
    return rate, mag, norm


def _tau(a: np.ndarray, gt_higher_better: np.ndarray, tol: float = SOLVER_TOL) -> Optional[float]:
    """tau_b between a measure and the (sign-aligned) ground truth; None when either
    side is constant (unrankable — counted separately, never scored as agreement)."""
    return _stats.tau_b(a, gt_higher_better, tol)


def redundancy_decisions(divergence: Dict[str, Any]) -> Dict[str, Any]:
    """Teste de sinais por celula com Holm entre as medidas, em cada limiar do plano (R1); a decisao
    principal e a de 0,95."""
    by_tau0 = {f"{t0:.2f}": _stats.holm({t: s["sign_test"][f"{t0:.2f}"]["p_value"]
                                        for t, s in divergence.items()}, alpha=0.05)
               for t0 in _stats.TAU0_SENSITIVITY}
    main = f"{_stats.DEFAULT_TAU0:.2f}"
    return {t: {"non_redundant": bool(by_tau0[main][t]),
                "non_redundant_by_tau0": {t0: bool(h[t]) for t0, h in by_tau0.items()},
                "sign_test_p_at_0.95": s["sign_test"][main]["p_value"],
                "median_tau_b": s["median"]}
            for t, s in divergence.items()}


def run_h4(per_cell: int = 30, n: int = 5, m: int = 4, master_seed: int = 20260605,
           n_scenarios: int = N_GT_SCENARIOS, tol: float = SOLVER_TOL,
           dist_names: Optional[List[str]] = None) -> Dict[str, Any]:
    grid = grid_pools((0.05, 0.10, 0.20, 0.30), per_cell, n, m, master_seed, infeasible=True)

    dist_names = dist_names or list(EVAL_DISTS)
    # tau[dist][metric][measure] -> per-instance values (aligned with cells[...])
    tau: Dict[str, Dict[str, Dict[str, List[float]]]] = {
        d: {g: {meas: [] for meas in MEASURES} for g in GT_METRICS} for d in dist_names}
    cells: Dict[str, Dict[str, Dict[str, List[str]]]] = {
        d: {g: {meas: [] for meas in MEASURES} for g in GT_METRICS} for d in dist_names}
    nonranking: Dict[str, int] = {meas: 0 for meas in MEASURES}
    # divergence (uniform pools): tau_b(eta_weighted, baseline)
    div_tau: Dict[str, List[float]] = {t: [] for t in BASELINE_TARGETS}
    div_cells: Dict[str, List[str]] = {t: [] for t in BASELINE_TARGETS}
    reversal_rates: List[float] = []
    pool_sizes: List[int] = []
    n_dropped = 0
    n_scored = 0

    for idx, inst in enumerate(grid):
        prob = Problem.from_schema(inst["problem"])
        prob.tol = tol
        cell = cell_of(inst["meta"])
        sols = inst["feasible"] + inst["infeasible"]
        if len(sols) < MIN_CANDIDATES:
            n_dropped += 1
            continue
        n_scored += 1
        pool_sizes.append(len(sols))
        scores = _scores_all(prob, sols)

        for meas in MEASURES:
            if _stats.is_constant(scores[meas], tol):
                nonranking[meas] += 1

        # validity: measure vs ground truth, one shared scenario set per (instance, dist)
        for dname in dist_names:
            kw = dict(EVAL_DISTS[dname]); dist = kw.pop("dist")
            seed = dist_seed(GT_SEED_BASE + idx, dname)
            A, b = sample_scenarios_dist(prob, n_scenarios, seed, dist=dist, **kw)
            rate, mag, norm = _gt_pool_metrics(prob, sols, A, b)
            gt_aligned = {"violation_rate": -rate, "mean_violation": -mag,
                          "normalized_violation": -norm}
            for gname, gt in gt_aligned.items():
                for meas in MEASURES:
                    t = _tau(scores[meas], gt, tol)
                    if t is not None:
                        tau[dname][gname][meas].append(t)
                        cells[dname][gname][meas].append(cell)

        # divergence: eta_weighted vs each baseline (redundancy decision inputs)
        for t_name in BASELINE_TARGETS:
            tt = _tau(scores["eta_weighted"], scores[t_name], tol)
            if tt is not None:
                div_tau[t_name].append(tt)
                div_cells[t_name].append(cell)
        rev = _stats.material_reversals(scores["eta_weighted"], scores["brittleness"])
        reversal_rates.append(rev["rate"])

    # ---- summaries ----
    head_to_head: Dict[str, Any] = {}
    for dname in dist_names:
        head_to_head[dname] = {}
        for gname in GT_METRICS:
            block = {}
            for meas in MEASURES:
                vals = tau[dname][gname][meas]
                if len(vals) >= 5:
                    block[meas] = _stats.redundancy_summary(
                        vals, cells[dname][gname][meas], n_boot=2000, seed=0)
                else:
                    block[meas] = {"n": len(vals), "median": None,
                                   "note": "too few rankable instances"}
            head_to_head[dname][gname] = block

    divergence = {t: _stats.redundancy_summary(div_tau[t], div_cells[t], n_boot=2000, seed=0)
                  for t in BASELINE_TARGETS}
    decisions = redundancy_decisions(divergence)

    return {
        "config": {
            "per_cell": per_cell, "n": n, "m": m, "master_seed": master_seed,
            "tolerance": tol, "solver": grid[0]["solver"],
            "n_scenarios": n_scenarios, "gt_seed_base": GT_SEED_BASE,
            "eval_dists": dist_names, "n_grid_instances": len(grid),
            "n_scored": n_scored, "n_dropped": n_dropped,
            "pool_size_median": float(np.median(pool_sizes)) if pool_sizes else None,
            "infeasible_stratum_target": N_INFEASIBLE,
            # Politica de flags (R4 Claim 6 amendment, 2026-06-11). eta_w NAO e flagueada:
            # e normalizada POR RESTRICAO (eta_w = sum p_j (1 - E[Z_j+]/beta_j)), nao um
            # transform deterministico de E[S]/B.
            "by_construction_flags": [
                {"cell": "['uniform']['mean_violation']['eta_aggregated']",
                 "kind": "shared-numerator",
                 "why": "o oraculo de magnitude bruta sob uniform e o numerador E[S] de "
                        "eta_agg = 1 - E[S]/B; B varia com x, entao eta_agg nao e funcao "
                        "so de E[S].",
                 "policy": "impressa com dagger; excluida de toda claim."},
                {"cell": "['uniform']['normalized_violation']['eta_aggregated']",
                 "kind": "full-tautology",
                 "why": "eta_agg = 1 - E[S]/B exatamente; sob uniform o oraculo "
                        "normalizado E a definicao de 1 - eta_agg, tau_b ~ 1 a menos de "
                        "ruido MC (dobra como validacao closed-form vs MC).",
                 "policy": "impressa com double-dagger; excluida de toda claim."},
                {"cell": "[misspecified]['normalized_violation']['eta_aggregated']",
                 "kind": "partial",
                 "why": "normalizador B compartilhado, mas a esperanca e sob Q != "
                        "referencia.",
                 "policy": "elegivel apenas como degradacao por misspecificacao."},
            ],
        },
        "head_to_head": head_to_head,
        "nonranking_fraction": {meas: (nonranking[meas] / n_scored if n_scored else None)
                                for meas in MEASURES},
        "divergence_eta_vs_baselines": divergence,
        "redundancy_decisions": decisions,
        "material_reversal_rate_vs_brittleness": {
            "mean_pair_rate": float(np.mean(reversal_rates)) if reversal_rates else None,
            "frac_instances_with_any": float(np.mean([r > 0 for r in reversal_rates]))
            if reversal_rates else None,
            "definition": "see _stats.material_reversals / ANALYSIS_PLAN.md",
        },
    }


def _main() -> int:
    ap = argparse.ArgumentParser(description="H4 head-to-head validity campaign.")
    ap.add_argument("--smoke", action="store_true", help="2 per cell, 2000 scenarios")
    ap.add_argument("--per-cell", type=int, default=30)
    args = ap.parse_args()
    from experiments.solver import solver_name
    suffix = "" if solver_name() == "cbc" else f"_{solver_name()}"
    if args.smoke:
        res = run_h4(per_cell=2, n_scenarios=2000)
        out = RESULTS_DIR / f"h4_head_to_head_smoke{suffix}.json"
    else:
        res = run_h4(per_cell=args.per_cell)
        out = RESULTS_DIR / f"h4_head_to_head{suffix}.json"
    RESULTS_DIR.mkdir(exist_ok=True)
    out.write_text(json.dumps(res, indent=2) + "\n")

    print("H4 — head-to-head validity (median tau_b vs ground truth)")
    for dname, block in res["head_to_head"].items():
        row = []
        for meas in MEASURES:
            s = block["violation_rate"][meas]
            row.append(f"{meas}={s['median']:.2f}" if s.get("median") is not None
                       else f"{meas}=--")
        print(f"  [{dname:<16}] " + "  ".join(row))
    print(f"  nonranking fractions: "
          f"{ {k: round(v, 2) for k, v in res['nonranking_fraction'].items() if v} }")
    print("  non-redundant at each threshold (sign test + Holm): " + str(
        {k: [t for t, r in v["non_redundant_by_tau0"].items() if r]
         for k, v in res["redundancy_decisions"].items()}))
    print(f"  wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
