# Analysis plan (backlog E6-S00; renamed from `PREREGISTER.md` in revision R1, E8-S06)

**Analysis plan — decision thresholds fixed before the runs; the commit timestamp is repository
evidence, NOT a third-party registration.** The thresholds and metrics below were committed before
the corresponding experiments were run; the git history is the audit trail for that ordering, and
no external registry was involved. Outcomes are recorded in the per-experiment result files
(`experiments/results/`), **never** edited back into this file.

## Statistical specification (revision R1)

The revision-R1 experiments (h1 re-analysis, h4 head-to-head, Block-B regeneration) implement
**this** specification; the per-hypothesis decision rules further below are the original (pre-R1)
plan, kept for the record (only the retired "pre-registered" headings are reworded).

- **Redundancy decision.** For each baseline `M`: an **exact one-sided binomial sign test at the
  grid-CELL level** of H0 "median τ_b(η, M) ≥ 0.95". Each cell (kind × mode × width) contributes
  one observation (its median per-instance τ_b); under H0 a cell-median falls strictly below 0.95
  with probability ≤ 1/2, and the test rejects when too many cells do. Cells, not instances, are
  the exchangeable units — instances within a cell share a generator configuration.
- **Multiple comparisons.** **Holm step-down** across baselines at family α = 0.05.
- **Confidence intervals.** **Cluster (cell-blocked) bootstrap percentile CIs** for medians:
  resample *cells* with replacement (keeping each resampled cell's instances intact), never
  individual instances — instance-level resampling understates variance because instances within a
  cell are not independent.
- **Sensitivity.** Every redundancy decision is reported at τ₀ ∈ {0.90, 0.95, 0.99}, not only at
  the headline 0.95.
- **Material reversal (formal definition).** For a candidate pair (i, j) within one instance's
  pool: a *material reversal* occurs when the baseline strictly prefers i by **more than 1 % of
  its in-pool range** (max − min of the baseline's values over the pool) while η strictly prefers
  j by **more than 0.01 absolute**. This replaces the informal "interior reversal" wording of the
  pre-R1 interpretation notes.

### H4 — head-to-head validity (the decisive comparison; referee Major 6, Q3)

Protocol (fixed with this specification; implemented by `experiments/h4_head_to_head.py`):

- **Question.** Not "does η order differently?" (divergence) but "who orders *better*?": for
  EVERY measure M ∈ {η_w, η_agg, brittleness, NVDIC, RRF, chance, bw, feasibility label,
  Γ-protection}, the per-instance Kendall τ_b between M's ranking and the realized-robustness
  ranking, summarized per evaluation distribution.
- **Ground truths.** Monte-Carlo violation rate and mean violation magnitude on one shared
  scenario set per (instance × distribution), drawn from each registered evaluation measure in
  `sampler.EVAL_DISTS` (uniform reference + truncated normals + one-factor Gaussian copulas with
  uniform marginals + adversarial mixtures). The scored measures stay interval-based throughout —
  only the oracle moves; how fast each measure's validity degrades under misspecification is a
  reported outcome (referee Major 3).
- **Pools.** The common protocol's pools PLUS a deliberately included nominally-infeasible
  stratum (labels kept; no feasibility filter) so Proposition 3's μ_j > 0 branch is exercised.
- **Degeneracy.** A measure constant on a pool is *unrankable* there: excluded from its own τ
  summaries and reported as a non-ranking fraction — degeneracy is never scored as agreement.
- **Flagged cell.** The (uniform oracle, mean-magnitude) column for η_agg is near-tautological
  (η_agg is a deterministic transform of E[S] under the reference measure) and is flagged
  "by construction" wherever printed.
- **Claim discipline (fixed before the run).** The full matrix is printed whatever it shows; the
  paper's claim is calibration + within-class resolution + measured degradation — dominance may
  be claimed only column-wise where the cluster-bootstrap CIs separate.

## Common protocol

- **Instances.** `experiments/generate.py` grid; **≥ 30 instances per cell**, a cell being
  (kind × mode × width). Everything seeded; the master seed is registered in `REPRODUCE.md`.
- **Candidate solutions per instance.** A fixed, seeded set spanning the robustness spectrum:
  a **protection-level spectrum** (CBC solves of the worst-case counterpart interpolated from the
  nominal data to the Soyster worst case at `L = 9` levels) plus **`R = 15` feasible
  vertices** obtained by maximizing random objective directions over the nominal constraints
  (rounded for integer/binary kinds). Deduplicated. The claim concerns *feasible* solutions, so only
  solutions that are **at least weakly feasible** are kept; instances left with **< 6 distinct
  feasible candidates are dropped** (count logged).

  > **Amendment 2026-06-05 (pre-run, after a 32-instance pilot).** The original protocol drew `R`
  > random points in the variable box `[0,U]^n`; the pilot showed these are almost always infeasible
  > (≈50 % of instances dropped, leaving only the robustness-gradient spectrum, which is unrepresentative
  > of the feasible region). Replaced with feasible-vertex sampling (maximize a random objective over
  > the nominal constraints — each result is nominal-feasible, hence weakly feasible). **Decision
  > thresholds and metrics are unchanged**; only the feasible-sampling method changed. The pilot's
  > numeric results are discarded; the run below is fresh.
  > **Amendment 2026-06-11 (R4, pre-re-run).** Three protocol upgrades from the fourth referee
  > round, committed *before* the corresponding campaign re-run (the git timestamp is the
  > evidence; outcomes are never edited back):
  > 1. **Exact chance baseline (R4 Claim 7).** The chance (1−ε)-quantile is upgraded from a
  >    4000-scenario Monte-Carlo quantile to the EXACT quantile of the closed-form aggregate CDF
  >    `F_S` (Theorem 1 machinery; `OPUUHardness.aggregate_cdf`), with exact per-constraint
  >    quantiles + Bonferroni aggregation as the documented fallback beyond 12 active
  >    constraints. Decision thresholds and test statistics are unchanged; every previously
  >    reported chance row is superseded by the re-run. The Monte-Carlo version remains
  >    registered as `chance_sampled` (cross-check only; in no experiment list).
  > 2. **Third ground-truth oracle (R4 Claim 6).** H4 adds the realized NORMALIZED mean
  >    violation `E_Q[S]/B_x` (B_x = Σ_j β_j, measure-free) alongside rate and raw magnitude.
  >    Tautology flags, declared up front: (uniform × normalized × η_agg) is a FULL tautology
  >    (η_agg = 1 − E[S]/B by definition; the cell is printed with a ‡ marker, excluded from
  >    every claim, and doubles as a closed-form-vs-MC validation); misspecified × normalized ×
  >    η_agg is partially tautological (shared normalizer, different measure) and is
  >    claim-eligible only as misspecification degradation. η_w is NOT flagged: it is
  >    per-constraint-normalized (Σ p_j(1 − E[Z_j⁺]/β_j)), not a deterministic transform of
  >    E[S]/B.
  > 3. **H3 grouping.** With the chance baseline exact, it moves from the train-sampled group
  >    to the analytic group in H3 (scores from the intervals); only bw remains train-sampled.
- **Ranking direction.** Within each instance, solutions are ranked by *robustness*: η descending,
  brittleness ascending, weak/strong label descending, realized violation rate ascending — so a
  perfect agreement yields Kendall `τ_b = +1`.
- **Statistics.** Per-instance Kendall `τ_b` and Spearman `ρ` (tie-corrected); aggregate the **median**
  and a **bootstrap 95 % CI** across instances. Report CIs, not just point estimates. Multiple
  comparisons across baselines use **Holm** correction at family α = 0.05.

## H1 — Non-redundancy / divergence (headline; E6-S01)

*Claim:* η orders solutions differently from each baseline on a non-trivial fraction of instances.

- **Non-redundancy targets (this run):** η_weighted vs **brittleness** and vs the **weak/strong
  feasibility** label. NVDIC and RRF are deferred until the E4-S02/S03 scorers exist; H1 will be
  **re-run** to include them, and that re-run supersedes this one for those baselines.
- **Internal consistency cross-check (not a non-redundancy target):** η_weighted vs η_aggregated.
- **Primary metric:** median over instances of Kendall `τ_b`(η_weighted ranking, baseline ranking).
- **Secondary:** top-1 disagreement rate (fraction of instances whose top-ranked solution differs);
  Spearman `ρ` distribution; and, on a seeded subset, the correlation of η with the Monte-Carlo
  realized violation rate (validity check).

### Decision rule (fixed in advance of the run)

For a baseline `M`:

- η is **REDUNDANT** w.r.t. `M` iff the median Kendall `τ_b`(η, M) ≥ **0.95**.
- H1 is **SUPPORTED** for `M` iff **(a)** the Holm-adjusted upper end of the bootstrap CI of the
  median `τ_b` is **< 0.95**, **and (b)** the top-1 disagreement rate is **≥ 10 %**.
- H1 is **REFUTED** (η is a mere relabeling) iff median `τ_b` ≥ 0.95 against **brittleness** — the
  worst-case measure η generalizes.

The **headline claim requires H1 SUPPORTED against brittleness.** Decisions are reported per baseline.

*Threshold rationale.* `τ_b = 0.95` is near-perfect rank agreement; below it η produces materially
different orderings. A 10 % top-1 disagreement floor operationalizes "non-trivial fraction."

## H2 — Correlation structure / within-class resolution (E6-S02)

*Claim:* η correlates positively with empirical robustness where expected, and **resolves within**
the ties of coarse baselines (it separates solutions that share an identical baseline value/label).

- **Metrics.** Per instance, Spearman ρ of η vs the realized Monte-Carlo robustness (−violation
  rate) and vs the other measures. Then **condition on the weak/strong feasibility label**: within
  each label class (strongly feasible; weakly feasible), measure η's spread (max − min η among the
  class members) and the within-class Spearman ρ(η, −violation rate). Aggregate medians across
  instances with ≥ 5 members in the class.

### Decision rule (fixed in advance of the run)

H2 is **SUPPORTED** iff both hold:
- **(H2a) agreement:** median Spearman ρ(η, −violation rate) ≥ **0.70** across instances;
- **(H2b) resolution:** within the dominant (weakly-feasible) class, the median η-spread ≥ **0.05**
  (η is not constant within the class) **and** the median within-class Spearman ρ(η, −violation
  rate) ≥ **0.30** (the resolution is meaningful — it still tracks realized robustness where the
  label is flat).

*Rationale.* (H2a) requires η to agree with empirical robustness overall; (H2b) requires that, where
the binary label cannot distinguish solutions, η both varies and varies *in the right direction*.

## H3 — Out-of-sample predictive validity (E6-S03)

*Claim:* selecting a solution by η yields out-of-sample robustness at least as good as selecting by
any baseline — η's ranking generalizes to unseen realizations.

- **Protocol.** Split each instance's uncertainty into **train** and **test** scenario sets (seeded,
  disjoint; `experiments/sampler.train_test_split`). Rank candidate solutions by each measure
  (analytic measures — η, brittleness, NVDIC, RRF — from the intervals; sampling measures — chance,
  bw — from the **train** scenarios only). Take each measure's top solution and evaluate its realized
  violation rate on the **held-out test** scenarios. For each baseline M let
  Δ_M = (test violation of M's pick) − (test violation of η's pick); positive Δ_M means η's pick is
  more robust out-of-sample.

### Decision rule (fixed in advance of the run)

H3 is **SUPPORTED vs baseline M** iff both hold:
- **(a) not worse on average:** mean Δ_M ≥ 0 with the bootstrap 95 % CI lower bound ≥ 0;
- **(b) wins the disagreements:** among instances where the two picks differ in test violation,
  η wins (lower test violation) at least **50 %** of the time.

The headline H3 claim requires SUPPORTED against **brittleness and NVDIC** (the worst-case and
closest-threat measures). Decisions are reported per baseline; ties (same solution picked) are
counted but excluded from the disagreement win-rate.

## Amendment 2026-12-28 — comparator corrections made AFTER seeing the results

> These are corrections of our own implementation, decided after the results were known. They are not
> part of what was fixed in advance. The text above is unchanged; outcomes are in the result files.
>
> 1. **Γ-protection (affects H3, H4 and the microgrid study).** The registered scorer took the minimum
>    of a per-row budget over all rows, and gave every row at most its number of uncertain terms. A row
>    with no active uncertain term therefore forced Γ(x) = 0, and a row that absorbs all its deviations
>    could hold a fully protected solution below one that can fail. Neither row can be violated by the
>    uncertainty, so neither should limit the budget; the comparison was unfair to Γ.
>    **Rule from now on.** (i) If x violates some row at the nominal (midpoint) data, Γ(x) = 0.
>    (ii) Otherwise only the rows whose worst-case violation over the box is positive count: Γ(x) is
>    the smallest, over those rows, of the largest Γ with nominal violation + (sum of the Γ largest
>    half-widths, fractional at the margin) ≤ 0. (iii) If no row counts (x is strongly feasible),
>    Γ(x) = +∞.
>    "Positive" and "violates" use the study-wide tolerance, applied to the row as a whole. It decides
>    whether a row counts; it does not filter single terms. Residue in several components of x can add up
>    past the tolerance of a row and change Γ. On the stored pools this does not happen: CBC and HiGHS
>    give the same Γ on every candidate.
>    *(Text corrected on 2026-12-28 after review; the rule did not change. The first version said that the
>    radius already gave +∞ "when nothing is uncertain", which is false when such a row is tight: it gave
>    0 (item 2). It also said that residue in x "cannot create a term".)*
>    **How the rule was chosen.** Two versions were seen in a quick calculation (4 000 scenarios,
>    reference measure only) before the choice: A, ignore only rows without active uncertain terms; B,
>    the rule above. B was chosen on the principle that only a row the uncertainty can violate limits
>    the budget, not on the number. In that calculation B favoured Γ more than A did. The full
>    recomputation reports the registered version, A, and B. Pools, scenarios, seeds, statistics and
>    thresholds do not change.
> 2. **Radius of robust feasibility (affects the CVRP study).** The scorer gave radius 0 to any x with a
>    row that is tight at the nominal data, even if the row carries no uncertainty. In the routing
>    instances the equality constraints are always such rows, so the radius was 0 for every route. That
>    said nothing about the radius.
>    **Rule from now on.** Same principle as for Γ: only a row the uncertainty can violate limits the
>    radius. The radius asks how far the uncertainty can be scaled, so here "can violate" means at some
>    scale: (i) if x violates some row at the nominal data, the radius is 0; (ii) otherwise it is the
>    smallest −(nominal violation) / half-width over the rows with positive half-width; (iii) if no row
>    has positive half-width, it is +∞. A row that the original box cannot violate, but a larger one can,
>    still limits a radius above 1, as before. "Positive" and "violates" use the study-wide tolerance,
>    applied to the row as a whole.
>    **What was known when this was written.** The rule was fixed after seeing that the old scorer ranks
>    no route, and before computing any corrected radius on a route. On the grid pools and the microgrid
>    plans no row is tight without uncertainty, so no radius there should change
>    (`experiments/check_radius_rows.py`). The routing study is rescored from the stored routes, without
>    a solver; pools, scenarios, seeds, statistics and thresholds do not change, and the result is
>    reported whatever it is.
