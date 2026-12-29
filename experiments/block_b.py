"""Block B regenerated — hardness across the design grid, with the signed diagnosis (R1).

The submitted manuscript's Block B (tab:blockB-summary) was hand-typed, had no
generating script, and its text claimed "hardness decreases monotonically as delta
grows" while the table rose in most cells (referee Major 5). This script makes the
block reproducible and resolves the contradiction by *stratifying by the hypothesis of
Proposition 3 (the signed width-monotonicity law)*: for a fixed x,
sign(d eta_j / d width) = sign(mu_j) once beta_j > 0 (while beta_j = 0, eta_j stays at 1), so

- stratum A ("all mu_j <= 0", nominally feasible): eta must be non-increasing in width;
- stratum B ("some mu_j > 0", nominally infeasible): rows with mu_j > 0 rise and
  rows with mu_j < 0 fall or stay at 1, so the mean may go either way (measured, not a theorem).

Two panels are produced:
1. FIELD: pools of candidate solutions re-solved per width cell (nominal / robust /
   midpoint + protection spectrum + random vertices + a deliberately infeasible
   stratum, NO feasibility filter — solutions labeled instead). Pool composition
   drifts with delta, so this panel is observational.
2. FIXED-X (the theorem's setting): the same instances regenerated at every width
   share their midpoint data (the width-0.05 pool's solutions are re-scored under
   centered enlargements of the SAME intervals) — the clean Prop-3 sweep, where
   the law is a theorem row by row and hence for the mean of stratum A only.

Outputs: results/block_b.json (per-cell, per-stratum means + mechanical monotonicity
verdicts), figures_blockB/hardness_vs_delta.pdf (regenerated, now script-backed), the
weak/strong instance-feasibility columns that absorb the dropped Block A, and the
candidate-level strongly-feasible share (referee R2, II.F.4: the instance-level
existence columns are 1.00 in every cell of this grid, so the printed calibration
column is the candidate-level share, where the erosion in delta is visible).

Run: python experiments/block_b.py            (full: 16 cells x 30)
     python experiments/block_b.py --smoke    (2 per cell)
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
from experiments.generate import _solve_max, generate_instance  # noqa: E402
from experiments.h4_head_to_head import _infeasible_candidates  # noqa: E402

RESULTS_DIR = Path(__file__).resolve().parent / "results"
FIG_DIR = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "figures_blockB"

BLOCK_B_SEED = 20260611          # registered in REPRODUCE.md (R1)
WIDTHS = (0.05, 0.10, 0.20, 0.30)
DENSITIES = (0.30, 0.50)
MODES = ("general", "rim")
KIND = "binary"                  # Block B is the 0-1 family (as in the submitted paper)
N_VARS, N_CONS = 6, 4
L_LEVELS = 7                     # protection-level solves per instance
R_RANDOM = 8                     # random-objective vertices per instance
MU_TOL = 0.0                     # nominal_violation ja aplica a tolerancia do estudo


def _nominal_mean_violation(problem: Problem, x: np.ndarray) -> np.ndarray:
    """mu_j = E[Z_j] under the uniform reference measure = the midpoint violation."""
    return problem.nominal_violation(x)


def _stratum(problem: Problem, x: np.ndarray) -> str:
    mu = _nominal_mean_violation(problem, x)
    return "some_mu_pos" if np.any(mu > MU_TOL) else "all_mu_nonpos"


def _pool(problem: Problem, c: np.ndarray, seed: int) -> List[List[float]]:
    """Candidate pool WITHOUT the weakly-feasible filter (solutions get labeled by
    feasibility class and mu-stratum instead): protection-level spectrum + random
    vertices + the deliberately infeasible stratum."""
    rng = np.random.default_rng(seed)
    U, cat = 1.0, "Binary"
    A_mid = 0.5 * (problem.lb_A + problem.ub_A)
    b_mid = 0.5 * (problem.lb_b + problem.ub_b)
    raw: List[np.ndarray] = []
    for gamma in np.linspace(0.0, 1.0, L_LEVELS):
        A_g = (1 - gamma) * A_mid + gamma * problem.ub_A
        b_g = (1 - gamma) * b_mid + gamma * problem.lb_b
        x = _solve_max(c, A_g, b_g, U, cat)
        if x is not None:
            raw.append(x)
    for _ in range(R_RANDOM):
        d = rng.normal(size=problem.n)
        x = _solve_max(d, A_mid, b_mid, U, cat)
        if x is not None:
            raw.append(x)
    seen, kept = set(), []
    for x in raw:
        key = tuple(np.round(np.asarray(x, dtype=float), 6))
        if key not in seen:
            seen.add(key)
            kept.append(list(map(float, x)))
    kept += _infeasible_candidates(problem, c, "binary", seed)
    return kept


def _eta_weighted(problem: Problem, x: List[float]) -> float:
    return float(score(problem, x, ["hardness_weighted"])["hardness_weighted"]["value"])


def _cell_rows(per_cell: int) -> List[Dict[str, Any]]:
    """The field + fixed-x sweep. Instances regenerated at every width SHARE their
    midpoint data (same seed => same A_mid/b_mid; width only scales the intervals),
    which is exactly Proposition 3's centered-enlargement setting."""
    root = np.random.default_rng(BLOCK_B_SEED)
    rows: List[Dict[str, Any]] = []
    for density in DENSITIES:
        for mode in MODES:
            seeds = [int(root.integers(0, 2**31 - 1)) for _ in range(per_cell)]
            # fixed-x reference pools: built once on the narrowest width
            ref_pools: Dict[int, List[List[float]]] = {}
            for width in WIDTHS:
                etas = {"all_mu_nonpos": [], "some_mu_pos": []}
                etas_fixed = {"all_mu_nonpos": [], "some_mu_pos": []}
                gaps: List[float] = []
                n_weak = n_strong = 0
                n_cand = n_cand_strong = 0
                for seed in seeds:
                    inst = generate_instance(N_VARS, N_CONS, density, width, mode, KIND, seed)
                    prob = Problem.from_schema(inst["problem"])
                    c = np.array(inst["meta"]["objective"], dtype=float)
                    labels = {s["label"]: np.array(s["x"], dtype=float)
                              for s in inst["solutions"]}
                    if "nominal" in labels:
                        n_weak += 1
                    if "robust" in labels:
                        n_strong += 1
                    if "nominal" in labels and "robust" in labels:
                        gaps.append(float(c @ labels["nominal"] - c @ labels["robust"]))
                    # FIELD panel: per-width pool, no filter, stratified
                    for x in list(map(lambda s: list(s["x"]), inst["solutions"])) + \
                            _pool(prob, c, seed):
                        xa = np.asarray(x, dtype=float)
                        strat = _stratum(prob, xa)
                        etas[strat].append(_eta_weighted(prob, x))
                        # calibracao a nivel de candidato: fracao do pool que e
                        # fortemente viavel (sup_g <= 0) — erode com delta, ao
                        # contrario das colunas de existencia por instancia.
                        n_cand += 1
                        if feasibility(prob, xa)["label"] == "strong":
                            n_cand_strong += 1
                    # FIXED-X panel: the width-0.05 pool re-scored at this width
                    if width == WIDTHS[0]:
                        ref_pools[seed] = [list(s["x"]) for s in inst["solutions"]] + \
                            _pool(prob, c, seed)
                    for x in ref_pools.get(seed, []):
                        strat = _stratum(prob, np.asarray(x, dtype=float))
                        etas_fixed[strat].append(_eta_weighted(prob, x))
                row = {
                    "width": width, "density": density, "mode": mode,
                    "n_instances": per_cell,
                    "weak_feasible_frac": n_weak / per_cell,
                    "strong_feasible_frac": n_strong / per_cell,
                    "strong_candidate_frac": (n_cand_strong / n_cand) if n_cand else None,
                    "n_candidates": n_cand,
                    "mean_gap": float(np.mean(gaps)) if gaps else None,
                }
                for panel, data in (("field", etas), ("fixed_x", etas_fixed)):
                    for strat, vals in data.items():
                        key = f"{panel}_{strat}"
                        row[f"{key}_mean_eta"] = float(np.mean(vals)) if vals else None
                        row[f"{key}_std_eta"] = float(np.std(vals)) if vals else None
                        row[f"{key}_n"] = len(vals)
                    pooled = data["all_mu_nonpos"] + data["some_mu_pos"]
                    row[f"{panel}_pooled_mean_eta"] = float(np.mean(pooled)) if pooled else None
                rows.append(row)
    return rows


def _verdicts(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Mechanical monotonicity verdicts per (density, mode, panel, stratum): is the
    mean eta non-increasing across widths? The Prop-3 prediction: True for
    all_mu_nonpos (especially on the fixed_x panel), typically False for some_mu_pos."""
    out: Dict[str, Any] = {}
    for density in DENSITIES:
        for mode in MODES:
            cell = [r for r in rows if r["density"] == density and r["mode"] == mode]
            cell.sort(key=lambda r: r["width"])
            for panel in ("field", "fixed_x"):
                for strat in ("all_mu_nonpos", "some_mu_pos"):
                    seq = [r[f"{panel}_{strat}_mean_eta"] for r in cell]
                    seq = [v for v in seq if v is not None]
                    key = f"{density}|{mode}|{panel}|{strat}"
                    if len(seq) < 2:
                        out[key] = {"trajectory": seq, "non_increasing": None}
                    else:
                        non_inc = all(b <= a + 1e-6 for a, b in zip(seq, seq[1:]))
                        non_dec = all(b >= a - 1e-6 for a, b in zip(seq, seq[1:]))
                        out[key] = {"trajectory": [round(v, 4) for v in seq],
                                    "non_increasing": non_inc, "non_decreasing": non_dec}
    return out


def _figure(rows: List[Dict[str, Any]]) -> Optional[Path]:
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except Exception:
        return None
    fig, axes = plt.subplots(1, 2, figsize=(10, 4), sharey=True)
    styles = {("all_mu_nonpos"): dict(color="tab:blue", marker="o"),
              ("some_mu_pos"): dict(color="tab:red", marker="s")}
    # titulo sem numero de proposicao (a numeracao do paper ja driftou uma vez —
    # referee R2, II.F.8b); a legenda LaTeX cita \ref{prop:monotone}.
    for ax, panel, title in ((axes[0], "field", "Field pools (composition drifts)"),
                             (axes[1], "fixed_x", "Fixed solutions (signed-law setting)")):
        for strat, st in styles.items():
            for density in DENSITIES:
                for mode in MODES:
                    cell = sorted([r for r in rows if r["density"] == density
                                   and r["mode"] == mode], key=lambda r: r["width"])
                    xs = [r["width"] for r in cell]
                    ys = [r[f"{panel}_{strat}_mean_eta"] for r in cell]
                    if any(v is None for v in ys):
                        continue
                    label = (f"{'μ⁺' if strat == 'some_mu_pos' else 'μ⁻'} "
                             f"d={density} {mode}")
                    ax.plot(xs, ys, alpha=0.7, label=label, **st)
        ax.set_xlabel("interval width δ")
        ax.set_title(title)
    axes[0].set_ylabel("mean weighted hardness η")
    axes[1].legend(fontsize=6, ncol=2)
    fig.tight_layout()
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    out = FIG_DIR / "hardness_vs_delta.pdf"
    fig.savefig(out)
    import matplotlib.pyplot as plt  # noqa: F811
    plt.close(fig)
    return out


def run_block_b(per_cell: int = 30) -> Dict[str, Any]:
    rows = _cell_rows(per_cell)
    verdicts = _verdicts(rows)
    # The headline diagnosis: does the mu_j>0 stratum drive any rises, and does the
    # feasible stratum obey the law in the theorem's (fixed-x) setting?
    fixed_feasible = [v for k, v in verdicts.items()
                      if k.endswith("fixed_x|all_mu_nonpos") and v["non_increasing"] is not None]
    fixed_ok = all(v["non_increasing"] for v in fixed_feasible) if fixed_feasible else None
    return {
        "config": {"seed": BLOCK_B_SEED, "per_cell": per_cell, "n": N_VARS, "m": N_CONS,
                   "kind": KIND, "widths": WIDTHS, "densities": DENSITIES, "modes": MODES,
                   "mu_tolerance": MU_TOL},
        "rows": rows,
        "monotonicity_verdicts": verdicts,
        "prop4_fixed_x_feasible_stratum_all_non_increasing": fixed_ok,
    }


def _main() -> int:
    ap = argparse.ArgumentParser(description="Block B regeneration + signed diagnosis.")
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--per-cell", type=int, default=30)
    args = ap.parse_args()
    per_cell = 2 if args.smoke else args.per_cell
    res = run_block_b(per_cell=per_cell)
    RESULTS_DIR.mkdir(exist_ok=True)
    out = RESULTS_DIR / ("block_b_smoke.json" if args.smoke else "block_b.json")
    out.write_text(json.dumps(res, indent=2) + "\n")
    fig = None if args.smoke else _figure(res["rows"])
    print("Block B — signed-monotonicity diagnosis")
    for key, v in res["monotonicity_verdicts"].items():
        if v["non_increasing"] is not None:
            print(f"  {key:<42} non-increasing={v['non_increasing']} "
                  f"trajectory={v['trajectory']}")
    print(f"  Prop-3 (fixed-x, feasible stratum) all non-increasing: "
          f"{res['prop4_fixed_x_feasible_stratum_all_non_increasing']}")
    print(f"  wrote {out}" + (f" and {fig}" if fig else ""))
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
