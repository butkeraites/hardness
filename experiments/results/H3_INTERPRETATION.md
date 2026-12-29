# H3 — Out-of-sample predictive validity: interpretation

**Experiment:** `experiments/h3_oos.py` · **Protocol:** `experiments/ANALYSIS_PLAN.md` (H3;
renamed from `PREREGISTER.md` in revision R1, thresholds fixed in advance at commit `d6c13f0`) ·
**Data:** `experiments/results/h3_oos.json`.
Adversarially audited (4 skeptics) before commit; this note is written to their corrections — it
deliberately does **not** claim more than the experiment shows.

## What the experiment does

Each instance's uncertainty is split into disjoint **train** and **test** scenario sets. Each measure
ranks the candidate solutions (analytic measures — incl. the exact chance quantile since the R4 amendment — from the intervals; bw from the *train*
scenarios only), its **top** solution is taken, and that solution's realized violation rate is
measured on the **held-out test** scenarios. For each baseline M,
Δ_M = test violation of M's pick − test violation of η's pick (positive ⇒ η's pick generalizes
better). The split is leak-free (verified: disjoint scenario rows, analytic measures never see test).

## Headline (re-run 2026-12-27): the protocol cannot tell the measures apart

η's pick never loses, **by construction**: all 169 pools contain a strongly feasible candidate, η = 1
exactly there, and such a candidate is never violated in the uncertainty box. Any measure that picks a
strongly feasible candidate ties with η. This is not evidence that η selects better.

| η's pick vs M's pick (uniform oracle) | W / T / L | reading |
|---|---|---|
| brittleness, RRF, bw, weak/strong label, Γ-protection | 0 / 169 / 0 | same zero-violation pick |
| chance-ε (exact) | 24 / 145 / 0 | the quantile is 0 on some solutions violated with probability < ε |
| NVDIC | 144 / 25 / 0 | **cannot choose**: 0 on every candidate, so its "pick" is the pool average |

Changes from the earlier version of this note: ties are decided at the study-wide tolerance, and a
tied measure is scored by the average over its tied candidates instead of the first one listed. That is
why the label's 11 wins disappear and the NVDIC count moves from 135 to 144. On 2026-12-28 the Γ scorer was
corrected after seeing the results (last amendment of the plan): only rows the uncertainty can violate limit
the budget, and η's 30 wins against Γ disappear.

A discriminating test needs pools **without** a strongly feasible candidate; the microgrid sites
(`experiments/case_microgrid_sites.py`) are such a case.
