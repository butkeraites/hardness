"""Shared statistics utilities for the experiment campaign (revision R1, backlog E8-S03/S10).

Implements the statistical specification appended to ``experiments/ANALYSIS_PLAN.md``,
fixing the referee's Major 6(ii)-(iv) and Minor 6:

- the redundancy decision is a **named test**: an exact one-sided binomial *sign test*
  at the grid-cell level for H0 "median tau_b >= tau0" (Holm step-down across baselines
  is kept, reused here);
- bootstrap CIs are **cluster bootstraps**: cells (the design strata) are resampled with
  replacement, not instances, so the CI respects the grid structure instead of dissolving
  it into i.i.d. draws;
- the redundancy threshold tau0 = 0.95 is *declared*, interpreted (tau_b >= 0.95 means
  at most 2.5% of solution pairs are ordered discordantly), and stress-tested at
  tau0 in {0.90, 0.95, 0.99};
- "material reversal" gets a formal definition replacing ad-hoc 1e-3 constants: the
  baseline strictly prefers i by more than ``eps_rel`` of its in-pool range while eta
  strictly prefers j by more than ``eps_eta`` absolute (eta lives on [0,1]).
"""

from __future__ import annotations

from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.stats import binomtest, kendalltau, spearmanr

from baselines.tolerance import SOLVER_TOL, tie_ranks, top_set

DEFAULT_TAU0 = 0.95
TAU0_SENSITIVITY = (0.90, 0.95, 0.99)
EPS_ETA = 0.01       # eta margin (absolute; eta is calibrated to [0,1])
EPS_REL = 0.01       # baseline margin (relative to its in-pool range)


def cluster_bootstrap_median(
    values: Sequence[float],
    cell_ids: Sequence[Any],
    n_boot: int = 5000,
    alpha: float = 0.05,
    seed: int = 0,
) -> Tuple[Dict[str, Any], np.ndarray]:
    """Percentile CI for the median of ``values`` under a cluster (cell-blocked)
    bootstrap: cells are resampled with replacement and every instance of a chosen
    cell enters the replicate. Returns ``(summary, boot_medians)``; the summary is
    JSON-safe, the bootstrap distribution is returned separately for reuse."""
    values = np.asarray(values, dtype=float)
    cell_ids = np.asarray(cell_ids)
    if values.size != cell_ids.size:
        raise ValueError("values and cell_ids must align.")
    cells = np.unique(cell_ids)
    idx_by_cell = {c: np.where(cell_ids == c)[0] for c in cells}
    rng = np.random.default_rng(seed)
    boot = np.empty(n_boot)
    for k in range(n_boot):
        pick = rng.choice(cells, size=cells.size, replace=True)
        sel = np.concatenate([idx_by_cell[c] for c in pick])
        boot[k] = np.median(values[sel])
    lo, hi = np.quantile(boot, [alpha / 2.0, 1.0 - alpha / 2.0])
    summary = {
        "n": int(values.size),
        "n_cells": int(cells.size),
        "median": float(np.median(values)),
        "ci_lower": float(lo),
        "ci_upper": float(hi),
        "method": "cluster bootstrap (resample cells), percentile",
    }
    return summary, boot


def per_cell_medians(values: Sequence[float], cell_ids: Sequence[Any]) -> np.ndarray:
    """Median of ``values`` within each cell (the sign test's unit of analysis)."""
    values = np.asarray(values, dtype=float)
    cell_ids = np.asarray(cell_ids)
    return np.array([np.median(values[cell_ids == c]) for c in np.unique(cell_ids)])


def sign_test_redundancy(cell_medians: Sequence[float], tau0: float = DEFAULT_TAU0) -> Dict[str, Any]:
    """Exact one-sided binomial sign test at the cell level for
    H0: "the median tau_b is >= tau0" (the measure is redundant with eta).

    Under H0 each cell median falls below tau0 with probability <= 1/2, so with k of
    n cell medians strictly below tau0 the p-value is P(Bin(n, 1/2) >= k). Cell medians
    exactly equal to tau0 are dropped (standard sign-test tie handling). Small n makes
    the test conservative — report n_cells alongside p."""
    a = np.asarray(cell_medians, dtype=float)
    a = a[~np.isnan(a)]
    ties = int(np.sum(a == tau0))
    below = int(np.sum(a < tau0))
    n = int(a.size - ties)
    if n == 0:
        return {"test": "exact binomial sign test (one-sided)", "tau0": float(tau0),
                "n_cells": 0, "n_below": 0, "p_value": 1.0}
    p = binomtest(below, n, 0.5, alternative="greater").pvalue
    return {
        "test": "exact binomial sign test (one-sided)",
        "tau0": float(tau0),
        "n_cells": n,
        "n_below": below,
        "p_value": float(p),
    }


def holm(pvals: Dict[str, float], alpha: float = 0.05) -> Dict[str, bool]:
    """Holm-Bonferroni step-down; returns {name: reject H0}. (Same procedure as the
    original h1_divergence._holm, centralized here.)"""
    ordered = sorted(pvals.items(), key=lambda kv: kv[1])
    k = len(ordered)
    reject, still = {}, True
    for i, (name, p) in enumerate(ordered):
        if still and p <= alpha / (k - i):
            reject[name] = True
        else:
            still = False
            reject[name] = False
    return reject


def material_reversals(
    eta: Sequence[float],
    other: Sequence[float],
    eps_eta: float = EPS_ETA,
    eps_rel: float = EPS_REL,
) -> Dict[str, Any]:
    """Formal material-reversal count between eta and a sign-aligned baseline
    (both 'higher = more robust'): pair (i, j) reverses materially iff the baseline
    strictly prefers i by more than ``eps_rel`` of its in-pool range while eta strictly
    prefers j by more than ``eps_eta`` absolute. Returns the count, the number of
    comparable pairs, and the most pronounced example (max product margin)."""
    eta = np.asarray(eta, dtype=float)
    other = np.asarray(other, dtype=float)
    n = eta.size
    rng_other = float(other.max() - other.min()) if n else 0.0
    if n < 2 or rng_other == 0.0:
        return {"n_pairs": 0, "n_reversals": 0, "rate": 0.0, "best": None,
                "eps_eta": eps_eta, "eps_rel": eps_rel}
    tol_other = eps_rel * rng_other
    count, best = 0, None
    for i in range(n):
        for j in range(n):
            if other[i] > other[j] + tol_other and eta[j] > eta[i] + eps_eta:
                count += 1
                margin = float((other[i] - other[j]) / rng_other * (eta[j] - eta[i]))
                if best is None or margin > best[0]:
                    best = (margin, i, j)
    n_pairs = n * (n - 1) // 2
    return {
        "n_pairs": int(n_pairs),
        "n_reversals": int(count),
        "rate": float(count / n_pairs) if n_pairs else 0.0,
        "best": None if best is None else {"margin": best[0], "i_other_prefers": best[1], "j_eta_prefers": best[2]},
        "eps_eta": float(eps_eta),
        "eps_rel": float(eps_rel),
    }


def redundancy_summary(
    tau_values: Sequence[float],
    cell_ids: Sequence[Any],
    tau0_grid: Sequence[float] = TAU0_SENSITIVITY,
    n_boot: int = 5000,
    alpha: float = 0.05,
    seed: int = 0,
) -> Dict[str, Any]:
    """The full per-baseline redundancy block: pooled median with cluster-bootstrap CI,
    per-cell medians, and the named sign test at every threshold in ``tau0_grid``
    (sensitivity row). JSON-safe."""
    summary, _ = cluster_bootstrap_median(tau_values, cell_ids, n_boot=n_boot,
                                          alpha=alpha, seed=seed)
    cm = per_cell_medians(tau_values, cell_ids)
    a = np.asarray(tau_values, dtype=float)
    summary["cell_medians"] = [float(v) for v in cm]
    summary["sign_test"] = {f"{t0:.2f}": sign_test_redundancy(cm, t0) for t0 in tau0_grid}
    summary["frac_below"] = {f"{t0:.2f}": float(np.mean(a < t0)) for t0 in tau0_grid}
    return summary


# --------------------------------------------------------------------------- empates
# Toda correlacao de postos e todo "primeiro colocado" do estudo passa por aqui, com a
# tolerancia unica de baselines/tolerance.py.

def _corr(a, b, tol: float, stat) -> Optional[float]:
    ra, rb = tie_ranks(a, tol), tie_ranks(b, tol)
    if ra.size < 2 or ra.max() == 0 or rb.max() == 0:
        return None
    return float(stat(ra, rb).statistic)


def tau_b(a: Sequence[float], b: Sequence[float], tol: float = SOLVER_TOL) -> Optional[float]:
    """Kendall tau_b com empates na tolerancia; None se um lado e constante (nao ordena)."""
    return _corr(a, b, tol, kendalltau)


def spearman(a: Sequence[float], b: Sequence[float], tol: float = SOLVER_TOL) -> Optional[float]:
    """Spearman com empates na tolerancia; None se um lado e constante."""
    return _corr(a, b, tol, spearmanr)


def is_constant(a: Sequence[float], tol: float = SOLVER_TOL) -> bool:
    return bool(tie_ranks(a, tol).max() == 0)


def lexicographic(primary: Sequence[float], secondary: Sequence[float],
                  tol: float = SOLVER_TOL) -> np.ndarray:
    """Nota unica (maior = melhor) da ordem lexicografica (primary, depois secondary)."""
    p, s = tie_ranks(primary, tol), tie_ranks(secondary, tol)
    return (p * (s.max() + 1) + s).astype(float)


def top_disagreement(a: Sequence[float], b: Sequence[float],
                     tol: float = SOLVER_TOL) -> Tuple[bool, bool]:
    """(conjuntos de melhores disjuntos, conjuntos de melhores nao identicos)."""
    ta, tb = top_set(a, tol), top_set(b, tol)
    return not (ta & tb), ta != tb


def holm_upper(boots: Dict[str, np.ndarray], tau0: float = DEFAULT_TAU0,
               alpha: float = 0.05) -> Dict[str, Dict[str, Any]]:
    """Condicao (a) do criterio anterior do H1: Holm sobre P*(mediana >= tau0) e o limite superior do IC
    percentil bilateral no nivel ajustado alpha/(k-i) de cada passo."""
    p = {k: float(np.mean(v >= tau0)) for k, v in boots.items()}
    reject = holm(p, alpha)
    out = {}
    for i, name in enumerate(sorted(p, key=p.get)):
        level = alpha / (len(p) - i)
        hi = float(np.quantile(boots[name], 1.0 - level / 2.0))
        out[name] = {"p": p[name], "holm_level": level, "ci_upper_holm": hi,
                     "met": bool(reject[name] and hi < tau0)}
    return out
