"""H3 — out-of-sample top-pick selection (backlog E6-S03).

Weak evidence: every pool has a strongly feasible candidate, eta always picks one, and such a
pick is never violated. So "eta never loses" says nothing specific about eta, and brittleness,
bw, the radius and the label tie with it on every instance.

Runs the analysis-plan protocol: split each instance's uncertainty into disjoint train/test
scenario sets; rank candidate solutions by each measure (analytic measures from the intervals,
sampling measures from the TRAIN scenarios only); take each measure's top solution and evaluate
its realized violation rate on the HELD-OUT test scenarios. For each baseline M,
Δ_M = test_violation(M's pick) − test_violation(η's pick); positive means η's pick generalizes
better. Decision per ANALYSIS_PLAN.md.

R4 amendment (Claim 7, 2026-06-11): the chance baseline is now EXACT (closed-form F_S
quantile via the registry) and therefore moves from the train-sampled group to the analytic
group — it scores from the intervals, like brittleness/NVDIC/RRF/gamma. Only bw remains
train-sampled (it is defined on scenarios).

R1 extension (referee Major 3/6): the held-out TEST oracle is additionally drawn from each
MISSPECIFIED evaluation distribution in ``sampler.EVAL_DISTS`` (training/scoring stays
uniform/interval-based — proper misspecification). The paper's "never worse than any
baseline" sentence survives ONLY if losses == 0 for every baseline under every evaluation
measure; otherwise the W/T/L table speaks and the sentence is deleted.

Run: python experiments/h3_oos.py
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List

import numpy as np
from scipy.stats import bootstrap

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem, score
from baselines.tolerance import SOLVER_TOL
from experiments import _stats
from experiments.h1_divergence import MIN_CANDIDATES, RESULTS_DIR, grid_pools
from experiments.sampler import (EVAL_DISTS, dist_seed, sample_scenarios_dist,
                                 train_test_split, violation_tensor)

ALPHA = 0.05
N_BOOT = 5000
N_SCENARIOS = 8000        # split 50/50 into train/test
H3_DIST_SEED_BASE = 5000  # per-instance offset for misspecified test draws (REPRODUCE.md)
BASELINES = ["brittleness", "nvdic", "rrf", "chance", "bw", "feasibility", "gamma"]


def _agg_pos(prob, x, A, b):
    """Per-scenario aggregate positive violation S_k."""
    return np.maximum(violation_tensor(prob, x, A, b), 0.0).sum(axis=1)


def _top_by_measure(prob: Problem, sols, train, scores_analytic):
    """Each measure's set of tied-top (most robust) solutions, ties at the study-wide
    tolerance. No index order breaks ties: the caller averages over the set (the expected
    outcome of a uniform tie-break). Analytic measures (incl. the exact
    chance quantile, R4 Claim 7) use the intervals; only bw uses the TRAIN scenarios."""
    tr_A, tr_b = train
    picks = {}
    # analytic: eta + brittleness/nvdic/rrf/feasibility/gamma/chance (robustness-aligned,
    # higher = better)
    score_arrays = {"eta": scores_analytic["eta"]}
    picks["eta"] = sorted(_stats.top_set(scores_analytic["eta"], prob.tol))
    for name in ("brittleness", "nvdic", "rrf", "feasibility", "gamma", "chance"):
        picks[name] = sorted(_stats.top_set(scores_analytic[name], prob.tol))
        score_arrays[name] = scores_analytic[name]
    # bw: highest floor-gated train feasibility fraction (train-sampled by definition)
    bwv = []
    for x in sols:
        S = _agg_pos(prob, x, tr_A, tr_b)
        _, sup_g = prob.violation_bounds(x)
        B = float(np.maximum(sup_g, 0.0).sum())
        worst = float(S.max())
        bwv.append(0.0 if (B > 0 and worst > 0.8 * B) else float(np.mean(S <= 0.0)))
    picks["bw"] = sorted(_stats.top_set(bwv, prob.tol))
    score_arrays["bw"] = np.array(bwv)
    # A baseline is "non-ranking" on this instance if its score is (near-)constant across candidates
    # -- it then cannot order them and its pick is arbitrary tie-breaking (notably NVDIC, whose
    # center/halfwidth violation degree is identically ~0 for every midpoint-feasible candidate).
    nonranking = {name: _stats.is_constant(arr, prob.tol) for name, arr in score_arrays.items()}
    return picks, nonranking


def _test_viol_rates(prob: Problem, sols, A: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.array([(violation_tensor(prob, x, A, b) > 0.0).any(axis=1).mean() for x in sols])


def run_h3(per_cell: int = 30, n: int = 5, m: int = 4, master_seed: int = 20260605,
           tol: float = SOLVER_TOL) -> Dict[str, Any]:
    grid = grid_pools((0.05, 0.20), per_cell, n, m, master_seed)
    dist_names = list(EVAL_DISTS)
    # deltas[dist][M]: test_viol(M-pick) - test_viol(eta-pick) under that test oracle
    deltas = {d: {b: [] for b in BASELINES} for d in dist_names}
    nonrank = {b: 0 for b in BASELINES}      # instances where baseline cannot rank (constant score)
    n_scored = 0

    for idx, inst in enumerate(grid):
        prob = Problem.from_schema(inst["problem"])
        prob.tol = tol
        sols = inst["feasible"]
        if len(sols) < MIN_CANDIDATES:
            continue
        n_scored += 1
        # Train/score side: analytic measures (incl. exact chance) use the intervals;
        # bw uses the uniform TRAIN half only.
        train, test_uniform = train_test_split(prob, N_SCENARIOS,
                                               seed=master_seed + 1000 + idx, test_frac=0.5)

        analytic = {"eta": [], "brittleness": [], "nvdic": [], "rrf": [],
                    "feasibility": [], "gamma": [], "chance": []}
        for x in sols:
            r = score(prob, x, ["hardness_weighted", "brittleness", "nvdic", "rrf",
                                "feasibility", "gamma", "chance"])
            analytic["eta"].append(r["hardness_weighted"]["value"])
            analytic["brittleness"].append(-r["brittleness"]["value"])
            analytic["nvdic"].append(-r["nvdic"]["value"])
            analytic["rrf"].append(r["rrf"]["value"])
            analytic["feasibility"].append(r["feasibility"]["value"])
            analytic["gamma"].append(r["gamma"]["value"])
            analytic["chance"].append(-r["chance"]["value"])  # quantil menor = mais robusto
        analytic = {k: np.array(v) for k, v in analytic.items()}

        picks, nonranking = _top_by_measure(prob, sols, train, analytic)
        for M in BASELINES:
            if nonranking.get(M, False):
                nonrank[M] += 1

        # Held-out TEST oracle, per evaluation distribution (Major 3): uniform keeps
        # the historical split; the others draw an independent misspecified test set.
        for dname in dist_names:
            if dname == "uniform":
                te_A, te_b = test_uniform
            else:
                kw = dict(EVAL_DISTS[dname]); dist = kw.pop("dist")
                te_A, te_b = sample_scenarios_dist(
                    prob, N_SCENARIOS // 2,
                    seed=dist_seed(master_seed + H3_DIST_SEED_BASE + idx, dname),
                    dist=dist, **kw)
            test_viol = _test_viol_rates(prob, sols, te_A, te_b)
            v_eta = test_viol[picks["eta"]].mean()
            for M in BASELINES:
                deltas[dname][M].append(float(test_viol[picks[M]].mean() - v_eta))

    def _decide(arr: List[float], n_nonrank: int) -> Dict[str, Any]:
        a = np.array(arr)
        res = bootstrap((a,), np.mean, confidence_level=1 - ALPHA, n_resamples=N_BOOT,
                        method="percentile", random_state=np.random.default_rng(0)) if np.ptp(a) > 0 else None
        lo = float(res.confidence_interval.low) if res else float(np.mean(a))
        hi = float(res.confidence_interval.high) if res else float(np.mean(a))
        wins = int(np.sum(a > 1e-12)); losses = int(np.sum(a < -1e-12))
        ties = int(a.size - wins - losses)
        discordant = wins + losses
        win_rate = (wins / discordant) if discordant else None      # undefined when no disagreement
        never_worse = losses == 0
        nonrank_frac = n_nonrank / a.size if a.size else 0.0
        # Honest verdict: distinguish "never worse (tie)" from a substantive win, and flag when the
        # baseline cannot rank the candidates at all (its 'pick' is arbitrary tie-breaking).
        if nonrank_frac >= 0.5:
            verdict = "baseline-cannot-rank"            # e.g. NVDIC blind to midpoint-feasible solutions
        elif wins > 0 and losses == 0:
            verdict = "eta-wins-some-never-loses"
        elif discordant == 0:
            verdict = "tie-eta-never-worse"
        else:
            verdict = "mixed"
        return {"mean_delta": float(np.mean(a)), "ci_lower": lo, "ci_upper": hi,
                "wins": wins, "losses": losses, "ties": ties,
                "discordant_win_rate": win_rate, "baseline_nonranking_fraction": float(nonrank_frac),
                "eta_never_worse": bool(never_worse), "verdict": verdict}

    per_dist = {d: {M: _decide(deltas[d][M], nonrank[M]) for M in BASELINES}
                for d in dist_names}
    never_worse_by_dist = {
        d: bool(all(per_dist[d][M]["eta_never_worse"] for M in BASELINES))
        for d in dist_names}
    return {
        "config": {"per_cell": per_cell, "n": n, "m": m, "master_seed": master_seed,
                   "n_scored": n_scored, "tolerance": tol, "solver": grid[0]["solver"],
                   "tie_break": "mean over the tied-top set",
                   "n_scenarios": N_SCENARIOS, "test_frac": 0.5,
                   "eval_dists": dist_names, "dist_seed_base": H3_DIST_SEED_BASE,
                   "preregistered_commit": "d6c13f0"},
        "per_baseline_delta": per_dist["uniform"],          # back-compat: the uniform block
        "per_dist_delta": per_dist,
        "headline_eta_never_worse_out_of_sample": never_worse_by_dist["uniform"],
        "headline_eta_never_worse_all_dists": bool(all(never_worse_by_dist.values())),
        "never_worse_by_dist": never_worse_by_dist,
        "note": ("H3 compares only each measure's TOP pick; scoring is interval-based for "
                 "every analytic measure (incl. the EXACT chance quantile, R4 Claim 7 "
                 "amendment 2026-06-11) and train-sampled only for bw, while the held-out "
                 "test oracle varies over EVAL_DISTS (Major 3). The paper may keep a "
                 "'never worse' sentence ONLY if headline_eta_never_worse_all_dists is "
                 "true; otherwise the W/T/L table speaks. NVDIC's positive Delta is "
                 "against the pool average, because it ties every candidate, not against a "
                 "working ranking. The divergence among non-top solutions is the H1/H4 result "
                 "(full-ranking tau_b), which a top-pick protocol cannot observe."),
    }


def _main() -> int:
    res = run_h3()
    RESULTS_DIR.mkdir(exist_ok=True)
    from experiments.solver import solver_name
    suffix = "" if solver_name() == "cbc" else f"_{solver_name()}"
    (RESULTS_DIR / f"h3_oos{suffix}.json").write_text(json.dumps(res, indent=2) + "\n")
    print("H3 — out-of-sample predictive validity (Delta_M = test_viol[M-pick] - test_viol[eta-pick])")
    for dname, block in res["per_dist_delta"].items():
        print(f"  [{dname}]")
        for M, d in block.items():
            wr = "n/a " if d["discordant_win_rate"] is None else f"{d['discordant_win_rate']:.2f}"
            nr = (f" nonrank={d['baseline_nonranking_fraction']:.0%}"
                  if d["baseline_nonranking_fraction"] > 0 else "")
            print(f"    vs {M:<12} meanD={d['mean_delta']:+.4f} "
                  f"CI[{d['ci_lower']:+.4f},{d['ci_upper']:+.4f}] "
                  f"W/T/L={d['wins']}/{d['ties']}/{d['losses']} winrate={wr} [{d['verdict']}]{nr}")
    print(f"  HEADLINE: eta never worse (uniform) = "
          f"{res['headline_eta_never_worse_out_of_sample']}; "
          f"never worse under EVERY eval dist = {res['headline_eta_never_worse_all_dists']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
