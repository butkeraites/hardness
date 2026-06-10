# H2 — Correlation structure / within-class resolution: interpretation

**Experiment:** `experiments/h2_correlation.py` · **Protocol:** `experiments/ANALYSIS_PLAN.md` (H2;
renamed from `PREREGISTER.md` in revision R1, thresholds fixed in advance at commit `d6c13f0`) ·
**Data:** `experiments/results/h2_correlation.json`.
Adversarially audited (4 skeptics) before commit; this note reflects their checks.

## Headline: H2 is supported

η correlates with the empirical robustness *and* resolves the solutions that the coarse weak/strong
feasibility label ties. At the primary configuration (n = 5, m = 4; 169 scored instances):

- **(H2a) agreement.** Median Spearman ρ(η, −realized violation rate) = **0.977**, CI [0.972, 0.982]
  (analysis-plan floor 0.70). η orders solutions essentially the way the Monte-Carlo realized
  robustness does. (Computed over the 144 instances where it is defined; the 25 excluded are
  all-strongly-feasible — η and the violation rate are both constant there, so Spearman is undefined.)
- **(H2b) within-class resolution.** Inside the dominant *weakly-feasible* class (81 % of candidates;
  every solution there shares the same binary label), η still varies — median η-spread **0.172**
  (floor 0.05) — and that variation is *in the right direction*: median within-class
  ρ(η, −violation rate) = **0.963** (floor 0.30), with all 120 qualifying instances ≥ 0.83.

So where the weak/strong label is flat, η both discriminates and discriminates correctly: it recovers
the realized-robustness ordering that the label cannot express. This is the "resolution within ties"
the measure is meant to provide.

## Honest scope

The realized violation rate is an independent Monte-Carlo estimate (disjoint evaluation seed), so the
agreement is not circular with the closed-form η. The within-class result is a property of the
candidate population, which spans a genuine robustness gradient (the protection-level spectrum from
nominal to worst case): the high within-class correlation confirms η tracks that gradient where the
label is constant — exactly the claim — rather than a statement about arbitrary weakly-feasible
points. Stable across seeds (within-class ρ medians 0.96–0.97 on two alternates).

## Bottom line

η agrees with empirical robustness (ρ ≈ 0.98) and, crucially, resolves *within* the weak/strong
feasibility class (within-class ρ ≈ 0.96) where the binary label gives no information — the H2 claim,
supported on both conjuncts.
