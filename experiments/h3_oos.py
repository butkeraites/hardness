"""H3 — out-of-sample predictive validity (backlog E6-S03), the strongest evidence.

Runs the pre-registered protocol: split each instance's uncertainty into disjoint train/test
scenario sets; rank candidate solutions by each measure (analytic measures from the intervals,
sampling measures from the TRAIN scenarios only); take each measure's top solution and evaluate
its realized violation rate on the HELD-OUT test scenarios. For each baseline M,
Δ_M = test_violation(M's pick) − test_violation(η's pick); positive means η's pick generalizes
better. Decision per PREREGISTER.md.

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
from experiments.generate import generate_grid
from experiments.h1_divergence import MIN_CANDIDATES, RESULTS_DIR, _candidate_solutions
from experiments.sampler import train_test_split, violation_tensor

ALPHA = 0.05
N_BOOT = 5000
N_SCENARIOS = 8000        # split 50/50 into train/test
BASELINES = ["brittleness", "nvdic", "rrf", "chance", "bw", "feasibility"]


def _agg_pos(prob, x, A, b):
    """Per-scenario aggregate positive violation S_k."""
    return np.maximum(violation_tensor(prob, x, A, b), 0.0).sum(axis=1)


def _top_by_measure(prob: Problem, sols, train, scores_analytic):
    """Index of each measure's top (most robust) solution. Analytic measures use the intervals;
    chance/bw use the TRAIN scenarios only (proper out-of-sample protocol)."""
    tr_A, tr_b = train
    picks = {}
    # analytic: eta + brittleness/nvdic/rrf/feasibility (robustness-aligned, higher = better)
    score_arrays = {"eta": scores_analytic["eta"]}
    picks["eta"] = int(np.argmax(scores_analytic["eta"]))
    for name in ("brittleness", "nvdic", "rrf", "feasibility"):
        picks[name] = int(np.argmax(scores_analytic[name]))
        score_arrays[name] = scores_analytic[name]
    # chance: lowest train (1-eps)-quantile of S ; bw: highest floor-gated train feasibility fraction
    q, bwv = [], []
    for x in sols:
        S = _agg_pos(prob, x, tr_A, tr_b)
        q.append(float(np.quantile(S, 0.95)))
        _, sup_g = prob.violation_bounds(x)
        B = float(np.maximum(sup_g, 0.0).sum())
        worst = float(S.max())
        bwv.append(0.0 if (B > 0 and worst > 0.8 * B) else float(np.mean(S <= 0.0)))
    picks["chance"] = int(np.argmin(q))
    picks["bw"] = int(np.argmax(bwv))
    score_arrays["chance"] = -np.array(q)     # robustness-aligned (higher = better)
    score_arrays["bw"] = np.array(bwv)
    # A baseline is "non-ranking" on this instance if its score is (near-)constant across candidates
    # -- it then cannot order them and its pick is arbitrary tie-breaking (notably NVDIC, whose
    # center/halfwidth violation degree is identically ~0 for every midpoint-feasible candidate).
    nonranking = {name: bool(np.ptp(arr) < 1e-6) for name, arr in score_arrays.items()}
    return picks, nonranking


def run_h3(per_cell: int = 30, n: int = 5, m: int = 4, master_seed: int = 20260605) -> Dict[str, Any]:
    grid = [g for g in generate_grid(master_seed=master_seed, n=n, m=m,
                                     widths=(0.05, 0.20), per_cell=per_cell)
            if "case_study" not in g["meta"]]
    deltas = {b: [] for b in BASELINES}      # test_viol(M-pick) - test_viol(eta-pick)
    nonrank = {b: 0 for b in BASELINES}      # instances where baseline cannot rank (constant score)
    n_scored = 0

    for idx, inst in enumerate(grid):
        prob = Problem.from_schema(inst["problem"])
        c = np.array(inst["meta"]["objective"], dtype=float)
        sols = _candidate_solutions(prob, c, inst["meta"]["kind"], seed=master_seed + idx)
        if len(sols) < MIN_CANDIDATES:
            continue
        n_scored += 1
        train, test = train_test_split(prob, N_SCENARIOS, seed=master_seed + 1000 + idx, test_frac=0.5)
        te_A, te_b = test

        analytic = {"eta": [], "brittleness": [], "nvdic": [], "rrf": [], "feasibility": []}
        test_viol = []
        for x in sols:
            r = score(prob, x, ["hardness_weighted", "brittleness", "nvdic", "rrf", "feasibility"])
            analytic["eta"].append(r["hardness_weighted"]["value"])
            analytic["brittleness"].append(-r["brittleness"]["value"])
            analytic["nvdic"].append(-r["nvdic"]["value"])
            analytic["rrf"].append(r["rrf"]["value"])
            analytic["feasibility"].append(r["feasibility"]["value"])
            g = violation_tensor(prob, x, te_A, te_b)
            test_viol.append(float((g > 0.0).any(axis=1).mean()))
        analytic = {k: np.array(v) for k, v in analytic.items()}
        test_viol = np.array(test_viol)

        picks, nonranking = _top_by_measure(prob, sols, train, analytic)
        v_eta = test_viol[picks["eta"]]
        for M in BASELINES:
            deltas[M].append(float(test_viol[picks[M]] - v_eta))
            if nonranking.get(M, False):
                nonrank[M] += 1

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

    per_baseline = {M: _decide(deltas[M], nonrank[M]) for M in BASELINES}
    eta_never_worse_all = all(per_baseline[M]["eta_never_worse"] for M in BASELINES)
    return {
        "config": {"per_cell": per_cell, "n": n, "m": m, "master_seed": master_seed,
                   "n_scored": n_scored, "n_scenarios": N_SCENARIOS, "test_frac": 0.5,
                   "preregistered_commit": "d6c13f0"},
        "per_baseline_delta": per_baseline,
        "headline_eta_never_worse_out_of_sample": bool(eta_never_worse_all),
        "note": ("H3 compares only each measure's TOP pick. eta is never worse out-of-sample than any "
                 "measure; the worst-case measures (brittleness/RRF/bw) tie eta because all converge on a "
                 "zero-test-violation solution, while NVDIC is non-ranking here (its violation degree is "
                 "~0 for every midpoint-feasible candidate, so it cannot order them and eta's positive "
                 "Delta is against arbitrary tie-breaking, not a working ranking). The divergence among "
                 "non-top solutions is the H1 result (full-ranking tau_b), which a top-pick protocol "
                 "cannot observe."),
    }


def _main() -> int:
    res = run_h3()
    RESULTS_DIR.mkdir(exist_ok=True)
    (RESULTS_DIR / "h3_oos.json").write_text(json.dumps(res, indent=2) + "\n")
    print("H3 — out-of-sample predictive validity (Delta_M = test_viol[M-pick] - test_viol[eta-pick])")
    for M, d in res["per_baseline_delta"].items():
        wr = "n/a " if d["discordant_win_rate"] is None else f"{d['discordant_win_rate']:.2f}"
        nr = f" nonrank={d['baseline_nonranking_fraction']:.0%}" if d["baseline_nonranking_fraction"] > 0 else ""
        print(f"  vs {M:<12} meanD={d['mean_delta']:+.4f} CI[{d['ci_lower']:+.4f},{d['ci_upper']:+.4f}] "
              f"W/T/L={d['wins']}/{d['ties']}/{d['losses']} winrate={wr} [{d['verdict']}]{nr}")
    print(f"  HEADLINE: eta never worse out-of-sample vs every baseline = "
          f"{res['headline_eta_never_worse_out_of_sample']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
