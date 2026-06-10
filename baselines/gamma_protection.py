"""Gamma-protection — Bertsimas–Sim budgeted protection level of a fixed solution (R1).

Replaces the old Block C (a scatter with no statistic, referee Major 12) with a real
scorer so the Γ-robustness comparison becomes a row of the head-to-head table.

For a fixed ``x``, each uncertain term can deviate from its nominal (midpoint) value by
its half-width; under a budget Γ the adversary moves the Γ worst terms (fractionally at
the margin, as in Bertsimas & Sim 2004) to their extremes. The per-constraint protected
violation is

    g_j(Γ) = mu_j + (sum of the Γ largest per-term half-widths of row j),

with ``mu_j`` the nominal violation and the interval right-hand side counted as one more
deviating term. ``g_j`` is piecewise-linear and non-decreasing in Γ, so the largest
budget the solution absorbs is found exactly by walking the sorted deviations:

    Gamma(x) = min_j max{ Γ >= 0 : g_j(Γ) <= 0 }.

Higher = more robust. Γ = 0 means the nominal point already violates some constraint;
Γ = (max terms per row) means strongly feasible (full deviation absorbed everywhere).
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from . import Problem, Scorer, register


def _gamma_for_row(mu: float, devs: np.ndarray) -> float:
    """Largest continuous Γ with mu + (sum of Γ largest devs) <= 0; devs >= 0."""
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
    # All deviations absorbed: the row is strongly feasible; cap at the term count.
    return float(len(devs))


def gamma_protection(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    x = np.asarray(x, dtype=float).reshape(-1)
    lo_term = np.minimum(problem.lb_A * x, problem.ub_A * x)   # (m, n)
    hi_term = np.maximum(problem.lb_A * x, problem.ub_A * x)
    mu = 0.5 * (lo_term + hi_term).sum(axis=1) - 0.5 * (problem.lb_b + problem.ub_b)
    half_A = 0.5 * (hi_term - lo_term)                          # (m, n) per-term half-widths
    half_b = 0.5 * (problem.ub_b - problem.lb_b)                # (m,) rhs as one more term

    gammas = np.array([
        _gamma_for_row(float(mu[j]), np.append(half_A[j], half_b[j]))
        for j in range(problem.m)
    ])
    value = float(gammas.min()) if gammas.size else 0.0
    return {
        "value": value,                       # higher = more robust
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
