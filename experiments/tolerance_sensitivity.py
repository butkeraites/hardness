"""How much do the conclusions depend on the tolerance? (baselines/tolerance.py)

Same cached candidate pools, only ``tol`` changes: 0 (raw floats, as in earlier versions) and
1e-12 .. 1e-4. A result is called STABLE when, between 1e-7 and 1e-5 (one decade either side of
the solver tolerance 1e-6), no decision changes and no median moves by more than 0.02.

Parts: ``residue`` (the size of nominal row violations left by each solver: where noise ends and
real violations begin), ``h1``, ``h4`` (uniform oracle), ``cvrp`` (Augerat A, k=8, both modes).

Run: python experiments/tolerance_sensitivity.py --part h1     (each part ~2-4 min; merges into
     results/tolerance_sensitivity[_highs].json). Needs only the cached pools, not a solver.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem
from experiments import pools
from experiments.solver import solver_name

TOLS = (0.0, 1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4)
STABLE_WINDOW, STABLE_SHIFT = (1e-7, 1e-6, 1e-5), 0.02
OUT = Path(__file__).resolve().parent / "results"


def residue() -> Dict[str, Any]:
    """|nominal violation| / row scale over every cached candidate meant to be nominally
    feasible: the largest value below the tolerance and the smallest above it."""
    out = {}
    for path in sorted((pools.POOLS_DIR / solver_name()).glob("*.jsonl.gz")):
        rel, n = [], 0
        for r in pools._read(path):
            if "problem" not in r:          # CVRP rows store routes only; judged via `cvrp`
                continue
            p = Problem.from_schema(r["problem"])
            for x in r["feasible"]:
                x = np.asarray(x, dtype=float)
                p.tol = 1.0
                scale = p.row_tol(x)
                p.tol = 0.0
                rel.append(p.nominal_violation(x) / scale)
                n += 1
        if not rel:
            continue
        v = np.concatenate(rel)
        noise, real = v[(v > 0) & (v <= 1e-6)], v[v > 1e-6]
        slack = np.abs(v[v < -1e-6])
        out[path.name.removesuffix(".jsonl.gz")] = dict(
            n_candidates=n, n_rows=int(v.size), n_positive_within_tol=int(noise.size),
            largest_within_tol=float(noise.max()) if noise.size else 0.0,
            n_positive_above_tol=int(real.size),
            smallest_above_tol=float(real.min()) if real.size else None,
            smallest_real_slack=float(slack.min()) if slack.size else None)
    return out


def h1(tol: float) -> Dict[str, Dict[str, Any]]:
    from experiments.h1_divergence import EXTRA, TARGETS, run_h1
    r = run_h1(gt_subset=0, tol=tol)
    out: Dict[str, Dict[str, Any]] = {"decisions": {}, "medians": {}, "other": {}}
    for t in TARGETS + EXTRA:
        s, d = r["summary"][t], r["decisions"].get(t)
        if d:
            out["decisions"][t] = d["non_redundant"]
        out["medians"][t] = s["kendall_tau_b"] and s["kendall_tau_b"]["median"]
        out["other"][t] = dict(nonranking=s["nonranking_fraction"], top1=s["top1_disagreement_rate"])
    return out


def h4(tol: float) -> Dict[str, Dict[str, Any]]:
    from experiments.h4_head_to_head import MEASURES, run_h4
    r = run_h4(tol=tol, dist_names=["uniform"])
    return {"decisions": {k: v["non_redundant"] for k, v in r["redundancy_decisions"].items()},
            "medians": {f"{m}|{g}": r["head_to_head"]["uniform"][g][m]["median"]
                        for g in ("violation_rate", "mean_violation") for m in MEASURES},
            "other": {"nonranking": r["nonranking_fraction"]}}


def cvrp(tol: float) -> Dict[str, Dict[str, Any]]:
    from experiments.case_cvrp import TARGETS, run
    out: Dict[str, Dict[str, Any]] = {"decisions": {}, "medians": {}, "other": {}}
    for mode in ("demand", "travel_time"):
        r = run(mode=mode, tol=tol)
        for t in TARGETS:
            d = r["decisions_non_redundancy"][t]
            out["decisions"][f"{mode}|{t}"] = d["non_redundant"]
            out["medians"][f"{mode}|{t}"] = d["median_tau_b_where_rankable"]
            out["other"][f"{mode}|{t}"] = d["nonranking_fraction"]
        out["other"][f"{mode}|nvdic_max"] = max(p["nvdic_max"] for p in r["per_instance"])
    return out


def stability(by_tol: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    win = [by_tol[f"{t:g}"] for t in STABLE_WINDOW]
    changed = [k for k in win[0]["decisions"] if any(w["decisions"][k] != win[0]["decisions"][k] for w in win)]
    shift = {}
    for k in win[0]["medians"]:
        v = [w["medians"][k] for w in win]
        shift[k] = 0.0 if all(x is None for x in v) else (
            None if any(x is None for x in v) else float(max(v) - min(v)))
    bad = [k for k, v in shift.items() if v is None or v > STABLE_SHIFT]
    return dict(stable=not changed and not bad, decisions_changed=changed, medians_moved=bad,
                max_median_shift=max((v for v in shift.values() if v is not None), default=0.0))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=["residue", "h1", "h4", "cvrp"], required=True)
    part = ap.parse_args().part
    if part == "residue":
        block: Dict[str, Any] = residue()
    else:
        by_tol = {f"{t:g}": globals()[part](t) for t in TOLS}
        block = dict(by_tolerance=by_tol, stability=stability(by_tol))
    path = OUT / f"tolerance_sensitivity{'' if solver_name() == 'cbc' else '_' + solver_name()}.json"
    res = json.loads(path.read_text()) if path.exists() else {}
    res[part] = block
    path.write_text(json.dumps(dict(sorted(res.items())), indent=1, allow_nan=False) + "\n")
    print(json.dumps(block if part == "residue" else block["stability"], indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
