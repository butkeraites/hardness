"""Gamma-protection — Bertsimas–Sim budgeted protection level of a fixed solution (R1).

Replaces the old Block C (a scatter with no statistic, referee Major 12) with a real
scorer so the Γ-robustness comparison becomes a row of the head-to-head table.

For a fixed ``x``, each uncertain term can deviate from its nominal (midpoint) value by
its half-width; under a budget Γ the adversary moves the Γ worst terms (fractionally at
the margin, as in Bertsimas & Sim 2004) to their extremes. The per-constraint protected
violation is

    g_j(Γ) = mu_j + (sum of the Γ largest per-term half-widths of row j),

with ``mu_j`` the nominal violation and the interval right-hand side counted as one more
deviating term. ``g_j`` is piecewise-linear and non-decreasing in Γ, so the largest budget
row j absorbs is found exactly by walking the sorted deviations. Only a row the uncertainty
can violate (worst case ``sup g_j > 0``) limits the solution:

    Gamma(x) = 0                                           if some mu_j > 0,
             = min over {j : sup g_j > 0} of max{ Γ >= 0 : g_j(Γ) <= 0 }   otherwise,
             = +inf                                        if no such row (strongly feasible).

Higher = more robust. Correction of 2026-12-28 (experiments/ANALYSIS_PLAN.md, last amendment):
``rule="registered"`` keeps the earlier scorer, in which a row without uncertain terms gave
0 and a row that absorbs everything capped Γ at its number of terms; ``rule="A"`` skips only
the rows without uncertain terms. Both exist for ``experiments/gamma_rules.py`` alone.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register


def _gamma_for_row(mu: float, devs: np.ndarray) -> float:
    """Largest continuous Γ with mu + (sum of Γ largest devs) <= 0; devs >= 0. When every
    deviation is absorbed the row has no limit; the number of terms is returned."""
    if mu > 0.0:
        return 0.0
    devs = np.sort(devs[devs > 0.0])[::-1]
    slack = -mu
    gamma = 0.0
    for d in devs:
        if d <= slack:
            slack -= d
            gamma += 1.0
        else:
            return gamma + slack / d
    return float(len(devs))


def gamma_protection(problem: Problem, x: np.ndarray, rule: str = "B") -> Dict[str, Any]:
    x = np.asarray(x, dtype=float).reshape(-1)
    lo_term = np.minimum(problem.lb_A * x, problem.ub_A * x)   # (m, n)
    hi_term = np.maximum(problem.lb_A * x, problem.ub_A * x)
    mu = problem.nominal_violation(x)
    devs = np.column_stack([0.5 * (hi_term - lo_term),          # per-term half-widths
                            0.5 * (problem.ub_b - problem.lb_b)])   # rhs as one more term
    if rule == "B":
        limits = problem.violation_bounds(x)[1] > 0.0
    elif rule == "A":
        limits = (mu > 0.0) | (devs > problem.row_tol(x)[:, None]).any(axis=1)
    elif rule == "registered":
        limits = np.ones(problem.m, dtype=bool)
    else:
        raise ValueError(f"unknown rule {rule!r}")

    gammas = np.full(problem.m, np.inf)
    for j in np.flatnonzero(limits):
        gammas[j] = _gamma_for_row(float(mu[j]), devs[j])
    value = float(gammas.min()) if gammas.size else np.inf
    return {
        "value": value,                       # higher = more robust; +inf = strongly feasible
        "gamma": value,
        "gamma_per_constraint": gammas.tolist(),
    }


SCORER = register(Scorer(
    name="gamma",
    higher_is_better=True,
    fn=gamma_protection,
    description="Bertsimas-Sim protection level: largest deviation budget the solution "
                "absorbs while staying feasible; higher is more robust.",
))
