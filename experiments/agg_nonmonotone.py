"""How often is the AGGREGATED hardness non-monotone in the interval width? (Remark in the paper)

On the H1 pools: every nominally feasible candidate x is held fixed while the half-widths of its
instance are scaled by s in (0, 3]. A candidate counts when at least two rows can be violated at
s = 3 (with one row the aggregated and the per-row forms coincide). It is non-monotone when
eta_agg rises by more than the study tolerance anywhere along the sweep; the weighted form, which
the sign law covers, is swept as a control.

Run: python experiments/agg_nonmonotone.py     (cached pools, no solver, ~1 min)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem, score
from baselines.tolerance import SOLVER_TOL
from experiments.h1_divergence import grid_pools

SCALES = np.linspace(0.05, 3.0, 25)
OUT = Path(__file__).resolve().parent / "results" / "agg_nonmonotone.json"


def main() -> int:
    counts = {"weighted": 0, "aggregated": 0}
    total, pools_any, pools_with = 0, 0, 0
    for row in grid_pools((0.05, 0.20), 30, 5, 4, 20260605):
        p = Problem.from_schema(row["problem"])
        A, b = 0.5 * (p.lb_A + p.ub_A), 0.5 * (p.lb_b + p.ub_b)
        dA, db = 0.5 * (p.ub_A - p.lb_A), 0.5 * (p.ub_b - p.lb_b)
        sweep = [Problem(lb_A=A - s * dA, ub_A=A + s * dA, lb_b=b - s * db, ub_b=b + s * db)
                 for s in SCALES]
        used, any_agg = 0, False
        for x in row["feasible"]:
            if (p.nominal_violation(x) > 0).any() or (sweep[-1].violation_bounds(x)[1] > 0).sum() < 2:
                continue
            r = [score(q, x, ["hardness_weighted", "hardness_aggregated"]) for q in sweep]
            used += 1
            for k in counts:
                eta = np.array([v[f"hardness_{k}"]["value"] for v in r])
                rises = bool((np.diff(eta) > SOLVER_TOL).any())
                counts[k] += rises
                any_agg |= rises and k == "aggregated"
        total += used
        pools_with += used > 0
        pools_any += any_agg
    res = {"scales": [float(SCALES[0]), float(SCALES[-1]), len(SCALES)], "n_candidates": total,
           "nonmonotone_candidates": counts,
           "fraction": {k: v / total for k, v in counts.items()},
           "n_pools": pools_with, "pools_with_any_aggregated": pools_any}
    OUT.write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps(res))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
