"""Block D, demoted to an exploratory remark — with the missing definitions supplied (R1).

The submitted Block D asserted "hardness predicts solver runtime" from a scatter, never
defined how a *solution-level* score becomes an *instance-level* predictor, and did not
control the obvious confounders (referee Major 12). This script supplies both:

- INSTANCE-LEVEL PREDICTOR (explicit definition): eta_inst := eta_weighted of the
  instance's nominal (midpoint-optimal) CBC solution — the canonical solution a modeler
  would compute first.
- RESPONSE: log of the CBC wall-clock time to solve the Soyster worst-case counterpart
  (median of ``REPEATS`` runs, to denoise).
- ANALYSIS: raw Spearman rho(eta_inst, log T) AND the partial correlation controlling
  (width delta, density, m, n) by OLS residualization — the confounder-adjusted number
  the paper's remark must cite. Expected outcome: the partial correlation collapses
  toward 0, in which case the remark reports both numbers and withdraws the claim.

Run: python experiments/block_d.py            (full design)
     python experiments/block_d.py --smoke    (reduced)
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

import numpy as np
from scipy.stats import pearsonr, spearmanr

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem, score  # noqa: E402
from experiments.generate import _solve_max, generate_instance  # noqa: E402

RESULTS_DIR = Path(__file__).resolve().parent / "results"
IMG_DIR = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "img"

BLOCK_D_SEED = 20260612      # registered in REPRODUCE.md (R1)
SIZES = ((10, 6), (14, 8), (18, 10))      # (n, m): binary MILPs with measurable CBC effort
WIDTHS = (0.05, 0.20)
DENSITIES = (0.30, 0.50)
PER_CELL = 10
REPEATS = 3                  # median-of-3 runtime to denoise


def _timed_solve(c, A, b, U, cat) -> float:
    t0 = time.perf_counter()
    _solve_max(c, A, b, U, cat)
    return time.perf_counter() - t0


def _rows(per_cell: int, sizes=SIZES) -> List[Dict[str, Any]]:
    root = np.random.default_rng(BLOCK_D_SEED)
    rows: List[Dict[str, Any]] = []
    for n, m in sizes:
        for width in WIDTHS:
            for density in DENSITIES:
                for _ in range(per_cell):
                    seed = int(root.integers(0, 2**31 - 1))
                    inst = generate_instance(n, m, density, width, "general", "binary", seed)
                    prob = Problem.from_schema(inst["problem"])
                    c = np.array(inst["meta"]["objective"], dtype=float)
                    labels = {s["label"]: np.array(s["x"], dtype=float)
                              for s in inst["solutions"]}
                    if "nominal" not in labels:
                        continue
                    eta_inst = float(score(prob, labels["nominal"],
                                           ["hardness_weighted"])["hardness_weighted"]["value"])
                    times = [_timed_solve(c, prob.ub_A, prob.lb_b, 1.0, "Binary")
                             for _ in range(REPEATS)]
                    rows.append({"n": n, "m": m, "width": width, "density": density,
                                 "seed": seed, "eta_nominal": eta_inst,
                                 "robust_solve_time_s": float(np.median(times))})
    return rows


def _partial_correlation(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
    eta = np.array([r["eta_nominal"] for r in rows])
    logT = np.log(np.maximum(np.array([r["robust_solve_time_s"] for r in rows]), 1e-6))
    Z = np.column_stack([
        [r["width"] for r in rows],
        [r["density"] for r in rows],
        [r["m"] for r in rows],
        [r["n"] for r in rows],
        np.ones(len(rows)),
    ])
    # OLS residualization of both variables on the confounders.
    def _resid(y):
        beta, *_ = np.linalg.lstsq(Z, y, rcond=None)
        return y - Z @ beta
    r_eta, r_logT = _resid(eta), _resid(logT)
    raw_s = spearmanr(eta, logT)
    partial_p = pearsonr(r_eta, r_logT)
    partial_s = spearmanr(r_eta, r_logT)
    return {
        "n_instances": len(rows),
        "raw_spearman_eta_vs_logT": {"rho": float(raw_s.statistic), "p": float(raw_s.pvalue)},
        "partial_pearson_controlling_width_density_m_n":
            {"rho": float(partial_p.statistic), "p": float(partial_p.pvalue)},
        "partial_spearman_on_residuals":
            {"rho": float(partial_s.statistic), "p": float(partial_s.pvalue)},
        "definition": ("eta_inst = eta_weighted(nominal CBC solution); "
                       "T = median CBC time of the Soyster worst-case MILP; "
                       "partial = OLS residualization on (width, density, m, n)"),
    }


def _figure(rows: List[Dict[str, Any]], analysis: Dict[str, Any]) -> None:
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except Exception:
        return
    eta = np.array([r["eta_nominal"] for r in rows])
    logT = np.log(np.maximum(np.array([r["robust_solve_time_s"] for r in rows]), 1e-6))
    sizes = np.array([r["n"] for r in rows])
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    sc = ax.scatter(eta, logT, c=sizes, cmap="viridis", s=18, alpha=0.7)
    fig.colorbar(sc, label="n (variables)")
    raw = analysis["raw_spearman_eta_vs_logT"]["rho"]
    par = analysis["partial_pearson_controlling_width_density_m_n"]["rho"]
    ax.set_xlabel("instance-level hardness  $\\eta_{w}$(nominal solution)")
    ax.set_ylabel("log CBC time, Soyster counterpart (s)")
    ax.set_title(f"Exploratory: raw Spearman $\\rho$={raw:.2f}; "
                 f"partial (|width, density, m, n) $\\rho$={par:.2f}")
    fig.tight_layout()
    IMG_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(IMG_DIR / "block_d_partial.png", dpi=130)
    plt.close(fig)


def _main() -> int:
    ap = argparse.ArgumentParser(description="Block D exploratory runtime analysis.")
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_args()
    per_cell = 2 if args.smoke else PER_CELL
    sizes = SIZES[:2] if args.smoke else SIZES
    rows = _rows(per_cell, sizes)
    analysis = _partial_correlation(rows)
    res = {"config": {"seed": BLOCK_D_SEED, "per_cell": per_cell, "sizes": list(sizes),
                      "widths": WIDTHS, "densities": DENSITIES, "repeats": REPEATS},
           "analysis": analysis, "rows": rows}
    RESULTS_DIR.mkdir(exist_ok=True)
    out = RESULTS_DIR / ("block_d_smoke.json" if args.smoke else "block_d.json")
    out.write_text(json.dumps(res, indent=2) + "\n")
    if not args.smoke:
        _figure(rows, analysis)
    a = analysis
    print("Block D (exploratory) — does solution-level hardness predict instance runtime?")
    print(f"  raw Spearman rho(eta, logT)        = {a['raw_spearman_eta_vs_logT']['rho']:+.3f} "
          f"(p={a['raw_spearman_eta_vs_logT']['p']:.1e})")
    print(f"  PARTIAL rho | (width,density,m,n)  = "
          f"{a['partial_pearson_controlling_width_density_m_n']['rho']:+.3f} "
          f"(p={a['partial_pearson_controlling_width_density_m_n']['p']:.1e})")
    print(f"  wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
