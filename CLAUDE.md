# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A research codebase for **hardness** — a continuous, normalized ([0,1]) robustness measure for linear programs under *interval* uncertainty. It accompanies the paper in `docs/Study_of_hardness/main.tex` (Butkeraites, Salles Neto, Lodwick). Hardness `η(x)` aggregates per-constraint *brittleness* `β_j(x)` (worst-case constraint violation over the uncertainty set) into a single scalar that ranks feasible solutions by how resistant they are to uncertainty.

Core definition (paper Eq. `hardness`): `η(x) = Σ_j p_j ∫₀¹ Pr(α·β_j(x) ≥ g_j(x,v) : v∈V) dα`, where `g_j` is the violation of constraint `j` under scenario `v`, `β_j` is the worst-case violation, and `p_j` are constraint weights.

## Setup & commands

- Python 3.11.7 (`.python-version`). Dependencies (`requirements.txt`): `numpy==2.3.2` and `matplotlib` (the latter only used by the plotting demos, e.g. `plantation_vs_aquisition`).
- Install: `pip install -r requirements.txt`.
- Run a module's built-in demo: `python hardness_fechado.py` or `python hardness_com_sampling.py`. There is no test suite, linter config, or build step — each file's `if __name__ == "__main__"` block is the entry point / smoke test.

## The two implementations (key architecture)

There are **two independent ways to compute the same hardness measure** — keep them conceptually aligned but note they share no code:

1. **`hardness_com_sampling.py` — empirical / Monte-Carlo.** Takes a precomputed matrix of constraint violations `g_j(x, v_k)` (shape `(N_scenarios, m_constraints)`) and estimates hardness numerically: `β_j = max_k g_j⁺`, then integrates the empirical CDF `Π̂(α)` over `α∈[0,1]` via `np.trapezoid`. This is the **aggregated** view (`S = Σ_j Z_j⁺`). Includes `bootstrap_hardness` (resampling CIs) and `compute_hardness_batch` (compare many solutions). Convention: `g ≤ 0` = no violation, `g > 0` = violation. Convergence: `η = 1` means full protection, `η → 0` means fragile.

2. **`hardness_fechado.py` — closed-form / analytical.** Computes the *exact* hardness for the interval-LP family without sampling. The chain is:
   - `LPIntervalConstraint(a_lo, a_hi, b_lo, b_hi)` describes one constraint `a·x ≤ b` with interval coefficients. `build_distribution(x)` turns it into the distribution of the violation `Z_j = a·x − b` for a *given* solution `x`, modeled as a sum of independent uniforms (offset constants are folded out of the random terms).
   - `GeneralizedUniformSum(l, r)` is that sum-of-uniforms distribution. It precomputes the inclusion–exclusion `τ_J` shifts and signs over the power set of components, giving a closed-form CDF `F(t)` and `∫₀ᵀ F` (`integral_F_0_T`). **Cost is exponential in K** (number of random terms per constraint) and, for `hardness_aggregated`, in `m` (number of constraints) — power sets over both.
   - `OPUUHardness(constraints, weights)` is the top-level calculator. `hardness(x, mode=...)` dispatches to:
     - `mode="weighted"`: `η = Σ_j p_j · (∫₀^{β_j} F_j)/β_j` — per-constraint, requires weights.
     - `mode="aggregated"`: exact CDF of the aggregate `S = Σ_j Z_j⁺` via nested inclusion–exclusion over subsets of constraints × power sets of each constraint's components; integrates `∫₀^B F_S` with `B = Σ_j β_j`. Weight-free.

### Encoding constraints (important convention)

Constraints are encoded in `≤ 0` form. A natural constraint like "need ≥ 200 units, where yield `v₁ ∈ [2,3]` per acre `x₁`" → `200 − (v₁·x₁ + y₁) ≤ 0` becomes coefficient intervals on the *negated* terms: `-v₁ ∈ [-3,-2]`, with `b = -200`. The `farmer_problem()` and `plantation_vs_aquisition()` functions in `hardness_fechado.py` are the worked reference examples (a 3-constraint wheat/corn/sugarcane planting problem) — copy their structure when building new instances.

## Conventions

- Variable names, docstrings, and comments are in **Portuguese**; identifiers/APIs are English. Match the surrounding language when editing a given file.
- `docs/Study_of_hardness/` is the formal paper (LaTeX, lualatex) with `figures_blockA..D/`; `docs/Aula_Hardness_26112025/` is lecture slides. The code's "Block B / aggregated / weighted" terminology maps directly onto the paper's structure — consult `main.tex` when the math is unclear.
