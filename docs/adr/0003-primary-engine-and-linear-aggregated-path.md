# 3. Primary engine: weighted η; aggregated η computed in O(m) by the mean-violation identity

- **Status:** Accepted
- **Date:** 2026-06-10
- **Deciders:** Butkeraites, Salles Neto, Lodwick
- **Backlog:** E8-S09 (engine), E8-S15/S16 (paper claims); referee report Majors 4 and 9, Questions 1 and 4

## Context

The referee report (`docs/Study_of_hardness/REFEREE_REPORT.md`) identified two intertwined problems:

1. **Major 9 — two measures, no primary.** The weighted form (`η = Σ p_j η_j`) and the aggregated form
   (`η_agg = (1/B)∫₀^B F_S`) have different properties — width-monotonicity holds only for the weighted
   form (the aggregated form is non-monotone on ≈40% of nominally-feasible instances, a locked negative
   result in `check_proofs.py`), scale invariance holds per-constraint only for weighted — yet the
   paper's abstract-level claims never said which engine they were about, and the experiments switched
   between them.
2. **Major 4 — the complexity narrative was wrong by the paper's own Lemma 1.** `hardness_aggregated`
   built the explicit aggregate CDF F_S by inclusion–exclusion over subsets of active constraints —
   exponential in m — and the CVRP study justified a sampling fallback by "2^m over m ≈ 100 is
   intractable". But the mean-violation identity (Lemma 1) plus linearity of expectation give
   `η_agg = 1 − (Σ_j E[Z_j⁺])/(Σ_j β_j)`: only the m per-constraint truncated means are needed, each
   already computable exactly from `GeneralizedUniformSum.integral_F_0_T` in O(2^{K_j}); linearity
   requires **no independence across constraints**. The exponential machinery was never needed for the
   number the paper ranks by.

## Decision

1. **The weighted form with default `p_j = 1/m` is THE hardness measure.** Every abstract-level claim
   is stated for it, with hypotheses (μ_j ≤ 0 for the monotone direction of the signed width law). The
   aggregated form is an explicitly-labeled, weight-free **variant**, kept because it is O(m), needs no
   weights, and is what the sampling engine estimates. It is *not* width-monotone, and the paper says so.
2. **`mode="aggregated"` is the linear path**: `η_agg = 1 − ΣE[Z_j⁺]/Σβ_j`, computed from the same
   per-constraint primitives the weighted mode already pays for. The value is mathematically identical
   to the F_S route (bit-identical on the farmer golden, three-way-checked against F_S and Monte Carlo
   in `check_proofs.check_aggregated_linear`); all committed goldens are unchanged.
3. **The explicit-F_S route survives as `mode="aggregated_fs"`** — cross-validation of Theorem 1 and
   the only route to distributional functionals of S (quantiles, P(S ≤ t)). It is guarded at ≤ 12
   active constraints in the math layer and mirrored in the service schema.
4. **The service cap is now per-constraint**: `HARDNESS_CLOSED_FORM_MAX_TERMS` (default 20) bounds
   max_j K_j — the honest cost driver (evaluating F_{Z_j} is a hypercube-slice volume, #P-hard in K_j;
   Dyer–Frieze 1988, Hanasusanto–Kuhn–Wiesemann 2016) — replacing the variable-count cap
   `HARDNESS_CLOSED_FORM_MAX_VARS`, which rejected cheap problems (100 variables, one uncertain term)
   and admitted expensive ones.
5. **Both modes expose per-constraint diagnostics** `expected_violation_per_constraint` (E[Z_j⁺]) and
   `p_violation_per_constraint` (P(Z_j > 0) = 1 − F_j(0)), so η is always reportable jointly with the
   violation probability (referee Major 8).

## Consequences

- CVRP-scale exact aggregated hardness (m ≈ 100, K_j = 1) computes in milliseconds; the sampling
  estimator is demoted to a cross-check, and the "2^m intractable" justification is retracted in the
  paper (`proofs/09-complexity.md`, "What this corrects in the submitted manuscript").
- The complexity story is a clean trichotomy (per-constraint exact O(2^{K_j}) / #P-hard in general;
  aggregated O(m); F_S exponential and optional) — formalized as §4 statements mirrored from
  `proofs/09-complexity.md`.
- API consumers see new result fields (additive); requests with many uncertain terms per constraint are
  now rejected with a K-based message; `aggregated_fs` requests above 12 constraints are rejected.
- The weighted-primary decision pins the paper's claim set; experiments label every reported number
  with its engine.
