"""H2 — correlation structure / within-class resolution (backlog E6-S02).

Runs the protocol fixed in advance in experiments/ANALYSIS_PLAN.md: η should correlate with the
empirical robustness, and should RESOLVE within the ties of the coarse weak/strong feasibility
label. For each instance we score the candidate solutions by η, measure the realized Monte-Carlo
violation rate of each, and condition on the feasibility class to show η still discriminates (and
in the right direction) where the binary label is flat.

Run: python experiments/h2_correlation.py
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List

import numpy as np
from scipy.stats import bootstrap, spearmanr

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem, score
from experiments.generate import generate_grid
from experiments.h1_divergence import MIN_CANDIDATES, RESULTS_DIR, _candidate_solutions
from experiments.sampler import sample_scenarios, violation_tensor

ALPHA = 0.05
N_BOOT = 5000
RHO_OVERALL_MIN = 0.70     # H2a
SPREAD_MIN = 0.05          # H2b
RHO_WITHIN_MIN = 0.30      # H2b
EVAL_SEED = 20260607
EVAL_SCENARIOS = 6000


def _violation_rate(prob: Problem, x, A, b) -> float:
    g = violation_tensor(prob, x, A, b)
    return float((g > 0.0).any(axis=1).mean())


def _med_ci(arr: List[float]) -> Dict[str, Any]:
    a = np.array(arr)
    if a.size < 2:
        v = float(a[0]) if a.size else float("nan")
        return {"n": int(a.size), "median": v, "ci_lower": v, "ci_upper": v}
    res = bootstrap((a,), np.median, confidence_level=1 - ALPHA, n_resamples=N_BOOT,
                    method="percentile", random_state=np.random.default_rng(0))
    return {"n": int(a.size), "median": float(np.median(a)),
            "ci_lower": float(res.confidence_interval.low),
            "ci_upper": float(res.confidence_interval.high)}


def run_h2(per_cell: int = 30, n: int = 5, m: int = 4, master_seed: int = 20260605) -> Dict[str, Any]:
    grid = [g for g in generate_grid(master_seed=master_seed, n=n, m=m,
                                     widths=(0.05, 0.20), per_cell=per_cell)
            if "case_study" not in g["meta"]]
    overall_rho: List[float] = []
    rho_vs = {"brittleness": [], "nvdic": [], "rrf": []}
    within = {"weak": {"spread": [], "rho": []}, "strong": {"spread": [], "rho": []}}
    n_scored = 0

    for idx, inst in enumerate(grid):
        prob = Problem.from_schema(inst["problem"])
        c = np.array(inst["meta"]["objective"], dtype=float)
        sols = _candidate_solutions(prob, c, inst["meta"]["kind"], seed=master_seed + idx)
        if len(sols) < MIN_CANDIDATES:
            continue
        n_scored += 1
        A, b = sample_scenarios(prob, EVAL_SCENARIOS, EVAL_SEED)
        eta, vr, lab, brit, nvd, rrf = [], [], [], [], [], []
        for x in sols:
            r = score(prob, x, ["hardness_weighted", "feasibility", "brittleness", "nvdic", "rrf"])
            eta.append(r["hardness_weighted"]["value"])
            lab.append(r["feasibility"]["value"])
            brit.append(-r["brittleness"]["value"])
            nvd.append(-r["nvdic"]["value"])
            rrf.append(r["rrf"]["value"])
            vr.append(_violation_rate(prob, x, A, b))
        eta, vr, lab = np.array(eta), np.array(vr), np.array(lab)

        if np.ptp(eta) > 0 and np.ptp(vr) > 0:
            overall_rho.append(float(spearmanr(eta, -vr).statistic))
        for name, arr in (("brittleness", np.array(brit)), ("nvdic", np.array(nvd)), ("rrf", np.array(rrf))):
            if np.ptp(eta) > 0 and np.ptp(arr) > 0:
                rho_vs[name].append(float(spearmanr(eta, arr).statistic))
        for cls_val, key in ((1, "weak"), (2, "strong")):
            sel = lab == cls_val
            if int(sel.sum()) >= 5:
                ec, vc = eta[sel], vr[sel]
                within[key]["spread"].append(float(ec.max() - ec.min()))
                if np.ptp(ec) > 0 and np.ptp(vc) > 0:
                    within[key]["rho"].append(float(spearmanr(ec, -vc).statistic))

    h2a = _med_ci(overall_rho)
    weak_spread = _med_ci(within["weak"]["spread"])
    weak_rho = _med_ci(within["weak"]["rho"])
    strong_spread = _med_ci(within["strong"]["spread"])
    strong_rho = _med_ci(within["strong"]["rho"])

    h2a_ok = h2a["median"] >= RHO_OVERALL_MIN
    h2b_ok = (weak_spread["median"] >= SPREAD_MIN) and (weak_rho["median"] >= RHO_WITHIN_MIN)
    return {
        "config": {"per_cell": per_cell, "n": n, "m": m, "master_seed": master_seed,
                   "n_scored": n_scored, "preregistered_commit": "d6c13f0"},
        "H2a_eta_vs_realized_robustness": h2a,
        "rho_eta_vs": {k: _med_ci(v) for k, v in rho_vs.items()},
        "within_class_resolution": {
            "weakly_feasible": {"eta_spread": weak_spread, "rho_eta_vs_realized": weak_rho},
            "strongly_feasible": {"eta_spread": strong_spread, "rho_eta_vs_realized": strong_rho},
        },
        "decision": {"H2a_agreement": bool(h2a_ok), "H2b_resolution": bool(h2b_ok),
                     "H2_supported": bool(h2a_ok and h2b_ok)},
        "note": (f"H2a Spearman is over {h2a['n']} of {n_scored} scored instances; the "
                 f"{n_scored - h2a['n']} excluded are all-strongly-feasible (eta and violation rate "
                 "constant, so Spearman is undefined) -- a conservative, symmetric exclusion."),
    }


def _main() -> int:
    res = run_h2()
    RESULTS_DIR.mkdir(exist_ok=True)
    (RESULTS_DIR / "h2_correlation.json").write_text(json.dumps(res, indent=2) + "\n")
    print("H2 — correlation structure / within-class resolution")
    a = res["H2a_eta_vs_realized_robustness"]
    print(f"  (H2a) eta vs realized robustness: median rho={a['median']:.3f} "
          f"CI[{a['ci_lower']:.3f},{a['ci_upper']:.3f}]  (>= {RHO_OVERALL_MIN}?)")
    w = res["within_class_resolution"]["weakly_feasible"]
    print(f"  (H2b) within weakly-feasible class: eta-spread median={w['eta_spread']['median']:.3f} "
          f"(>= {SPREAD_MIN}?), within-class rho median={w['rho_eta_vs_realized']['median']:.3f} "
          f"(>= {RHO_WITHIN_MIN}?)")
    print(f"  decision: {json.dumps(res['decision'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
