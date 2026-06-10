# Experiment pre-registration (backlog E6-S00)

**Committed BEFORE any H-experiment is run.** The commit timestamp of this file is the audit
artifact that the falsification thresholds were fixed in advance, not chosen after seeing results.
Outcomes are recorded in the per-experiment result files (`experiments/results/`), **never** edited
back into this file.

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

### Pre-registered decision rule (fixed now)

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

### Pre-registered decision rule (fixed now)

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

### Pre-registered decision rule (fixed now)

H3 is **SUPPORTED vs baseline M** iff both hold:
- **(a) not worse on average:** mean Δ_M ≥ 0 with the bootstrap 95 % CI lower bound ≥ 0;
- **(b) wins the disagreements:** among instances where the two picks differ in test violation,
  η wins (lower test violation) at least **50 %** of the time.

The headline H3 claim requires SUPPORTED against **brittleness and NVDIC** (the worst-case and
closest-threat measures). Decisions are reported per baseline; ties (same solution picked) are
counted but excluded from the disagreement win-rate.
