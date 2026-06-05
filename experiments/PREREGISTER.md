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
