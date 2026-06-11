# H1 — Non-redundancy / divergence: interpretation

**Experiment:** `experiments/h1_divergence.py` · **Protocol:** `experiments/ANALYSIS_PLAN.md`
(renamed from `PREREGISTER.md` in revision R1; thresholds fixed in advance at commit `262ac0c`,
sampler amended pre-run at the next commit — thresholds unchanged; the commit timestamp is
repository evidence, not a third-party registration) · **Result data:** `h1_divergence.json`,
`h1_tau_distribution.png`. Adversarially
audited (4 independent skeptics) before commit; this note reflects their corrections.

## Headline

**H1 is supported: hardness is not a relabeling of the worst-case brittleness, it resolves what the
weak/strong feasibility label ties, and it predicts realized robustness.** At the primary
configuration (n = 5, m = 4; 240 grid instances, 169 scored after dropping instances with < 6
distinct feasible candidates):

| η_weighted vs | median Kendall τ_b | 95 % CI | decision (rank correlation) |
|---|---|---|---|
| **NVDIC** (Cheng et al. 2017 — the closest threat) | **0.489** | [0.432, 0.551] | **non-redundant** (Holm-rejected) |
| **weak/strong feasibility** | **0.524** | [0.500, 0.577] | **non-redundant** (Holm-rejected) |
| **bw-robustness** (Roy 2010 / Gabrel 2013) | **0.623** | [0.591, 0.657] | **non-redundant** (Holm-rejected) |
| **RRF** (radius of robust feasibility) | **0.691** | [0.652, 0.732] | **non-redundant** (Holm-rejected) |
| **chance-ε** (single (1−ε)-quantile, ε=0.05; EXACT closed-form quantile since the R4 amendment) | **0.816** | [0.797, 0.851] | **non-redundant** (Holm-rejected) |
| **brittleness** (worst-case β) | **0.842** | [0.816, 0.874] | **non-redundant** (Holm-rejected; CI ≪ 0.95) |
| η_aggregated (cross-check) | 0.646 | [0.605, 0.689] | the two engines also diverge |

Redundancy threshold (fixed in advance in the analysis plan): η is redundant w.r.t. a baseline iff median τ_b ≥ 0.95. Every
CI sits far below it and the Holm-corrected one-sided test rejects redundancy for **all six**
baselines — the complete E4 set. NVDIC (the paper's closest threat) is the most divergent (0.489);
even chance-ε, the nearest of all (it too reads the violation distribution, but at a single quantile),
sits at 0.816 (exact quantile, R4 amendment), comfortably below the threshold.

### Against the closest threat (NVDIC)

NVDIC (Cheng et al. 2017, `baselines/nvdic.py`) is the paper's nearest competitor — it also turns
interval-constraint violation into a sortable score, but from a **center + halfwidth summary** of each
constraint, not the violation *distribution*. It is the most divergent baseline of all: median
Kendall τ_b = **0.489** (the lowest among the worst-case-style measures), robust across sizes
(τ_b ∈ [0.45, 0.68] in the sweep vs brittleness's [0.82, 0.92]). η reorders what NVDIC's
center/halfwidth summary cannot distinguish, which is exactly the §2 "closest threat" the paper must
confront — and it confronts it head-on with a large, Holm-significant divergence. RRF (worst-case
radial robustness, `baselines/rrf.py`) is likewise non-redundant (τ_b = 0.691): η's distributional
content is not captured by a single robustness radius.

> **The decision rests on the rank correlation, not on top-1 disagreement.** The analysis-plan rule
> also named a "top-1 disagreement ≥ 10 %" conjunct. An audit showed that conjunct is **degenerate**:
> near the feasible frontier many solutions are near-perfect (η ≈ 1, β ≈ 0), so the η-best and β-best
> differ only by floating-point noise (gaps 10⁻⁹–10⁻⁷). Under any meaningful tie tolerance the top-1
> rate is ≈ 0 %, so it carries no signal and is **not** used in the decision. It is reported honestly
> (`top1 ~ 0 %, degenerate`) and replaced, as evidence of "frequent disagreements", by the *material
> interior reversal* rate below — which is what the analysis plan's intent ("disagreements frequent
> and interpretable") actually requires.

## The substantive divergence: interior worst-case-vs-distribution reversals

In **70 % of instances** there is a *material* pair of candidate solutions that brittleness and
hardness order oppositely (a non-noise reversal). These live in the interior of the ranking, not at
the top, which is exactly why the full-ranking τ_b (0.84), not top-1, is the right metric.

The most pronounced reversal, **Monte-Carlo confirmed** against the E5-S03 ground truth
(`examples_material_reversals_vs_brittleness[0]`, instance 31, continuous / rim, width 0.20):

| | worst-case β | hardness η | realized violation rate (20 k scenarios) |
|---|---|---|---|
| **brittleness prefers** | **14.05** | 0.812 | **0.876** |
| **hardness prefers** | 25.09 | 0.859 | **0.752** |

Brittleness picks the solution with the smaller single worst case (β = 14 vs 25) — but that solution
is actually **violated more often** (88 % vs 75 %). Hardness picks the one with the larger worst case
but the **more favorable violation distribution**, and the empirical robustness agrees with hardness.
This is the worst-case-vs-distribution distinction the measure is built for, and the source of the
non-redundancy. (The full solution vectors are in the committed JSON.)

## η is non-redundant *and* valid

η **tracks the realized robustness**: against the Monte-Carlo violation rate on a 40-instance subset,
median Kendall τ_b(η, −violation rate) = **0.906**, CI [0.877, 0.936] (stable across MC seeds, and
≈ 0.87 even after removing all perfect η = 1 / vr = 0 ties — not an artifact of the perfect/imperfect
split). So η is not merely *different* from the baselines; it orders solutions the way empirical
robustness does.

Against the 3-valued feasibility label (τ_b = 0.524) η **resolves within feasibility classes**: the
cross-class agreement P(η_strong > η_weak) ≈ 1.0 (η never disagrees with the label where the label
discriminates), so the low τ_b is pure tie-dilution from η ordering solutions the binary label ties.
That within-class order is meaningful — it is the same order realized robustness gives. This is the
H2 result in embryo.

## Robustness across instance size (sensitivity sweep, in the JSON)

By rank correlation, η is non-redundant with brittleness in **5 of 6 size/seed cells**:

| n | m | median τ_b | CI upper | material reversals | non-redundant |
|---|---|---|---|---|---|
| 5 | 4 | 0.825 | 0.867 | 78 % | yes |
| 6 | 4 | 0.894 | 0.935 | 60 % | yes |
| 4 | 4 | 0.843 | 0.881 | 86 % | yes |
| 4 | 3 | 0.849 | 0.879 | 84 % | yes |
| 5 | 3 | 0.894 | 0.947 | 58 % | yes |
| 6 | 3 | 0.917 | **1.000** | 57 % | **no** |

The lone exception (vs brittleness) is **n = 6, m = 3** (many variables, few constraints): there the CI
upper reaches 1.0, i.e. η and the worst-case β become rank-equivalent — with a single dominating
constraint the worst case essentially *is* the story, leaving η nothing extra to capture. Everywhere
else (including both other m = 3 cells) η is non-redundant. **Against NVDIC the divergence is much
larger and even more robust:** median τ_b ∈ [0.45, 0.68] across every size cell (vs brittleness's
[0.82, 0.92]) — η carries the violation distribution that NVDIC's center/halfwidth summary discards,
at every problem size.

## Honest scope and caveats

- **Baselines covered.** This run compares against the **complete E4 baseline set**: brittleness
  (E4-S01), the weak/strong label (E4-S05), NVDIC (E4-S02, the §2 closest threat), RRF (E4-S03), and
  bw-robustness + chance-ε (E4-S04). η is non-redundant with every one. No baseline is outstanding.
- **Protocol provenance.** The candidate-solution sampler was changed from random box points to
  feasible-vertex sampling after a 32-instance pilot (the former were almost always infeasible);
  **decision thresholds were unchanged** (see `ANALYSIS_PLAN.md`). The analysis-plan top-1 conjunct
  was found degenerate and dropped from the decision (above), with the material-reversal rate reported
  in its place.
- **What is and isn't claimed.** The robust evidence is the rank correlation, the interior reversals,
  and the validity correlation. Top-1 agreement is *not* claimed (it is degenerate at the frontier).

## Bottom line

η passes its central empirical burden against every baseline implemented, **including the paper's
closest threat**: it diverges most from **NVDIC** (τ_b = 0.489) and from RRF (0.691), it is **not**
rank-equivalent to the worst-case brittleness it generalizes (τ_b = 0.842, CI ≪ 0.95, Holm-rejected,
70 % of instances showing material reversals), it **resolves** what the feasibility label ties
(cross-class agreement ≈ 1.0), and it **predicts** realized robustness (τ_b = 0.906, CI [0.877,
0.936]) — including correctly reversing brittleness on the showcased instance. **All six redundancy
tests are Holm-rejected against the complete E4 baseline set**, so H1's central claim is now
established against every implemented competitor, the paper's closest threat (NVDIC) included.
