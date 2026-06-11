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

## Headline (honest): η is never worse out-of-sample than any measure

Across all six baselines and 169 instances, **η's selected solution is never more violated on the
held-out test set than any baseline's pick** (zero losses everywhere). But the comparison separates
into three quite different cases, which must not be conflated:

| η's pick vs M's pick | mean Δ_M | W / T / L | reading |
|---|---|---|---|
| brittleness | 0.000 | 0 / 169 / 0 | **tie** — η never worse |
| RRF | 0.000 | 0 / 169 / 0 | **tie** — η never worse |
| bw-robustness | 0.000 | 0 / 169 / 0 | **tie** — η never worse |
| chance-ε (exact) | +0.004 | 24 / 145 / 0 | η wins some, loses none (modest) |
| weak/strong label | +0.057 | 11 / 158 / 0 | η wins some, loses none |
| NVDIC | +0.567 | 135 / 34 / 0 | **NVDIC cannot rank here** (see below) |

- **Ties with the worst-case measures (brittleness, RRF, bw).** All of these and η converge on a
  *zero-test-violation* top solution, so their picks are equally robust out-of-sample (Δ = 0). This is
  "η is never worse," *not* "η beats them" and *not* "they pick the same solution" (η and brittleness
  pick different indices on 22 instances, but with identical test violation). Their CI is a
  no-bootstrap fallback (the Δ array is identically zero), and the win-rate is undefined (no
  disagreements) — reported as such in the JSON.
- **NVDIC is non-ranking on this candidate population.** Every candidate is feasible at the interval
  midpoint, and the NVDIC violation degree is identically ≈ 0 there (max $|$center$|$ ≈ $10^{-8}$
  across all instances; flagged `baseline_nonranking_fraction = 100%`). NVDIC therefore *cannot order*
  these solutions; its "pick" is arbitrary tie-breaking that lands on fragile vertices. The +0.567 is
  η beating that tie-breaking noise, **not** η out-predicting a working NVDIC ranking — so we do not
  claim an out-of-sample win over NVDIC here. (That NVDIC is *blind* among midpoint-feasible solutions
  is itself the H1/H2 point: η discriminates exactly where the summary measure is flat.)
- **Genuine, if modest, separation** appears only against the chance-quantile and the feasibility
  label: η's pick is strictly more out-of-sample-robust on a handful of instances and never worse.

## Why this does not undercut non-redundancy (cross-reference H1)

A top-pick tie with the worst-case measures is expected and consistent with H1: η's non-redundancy
lives in the **interior of the full ordering** (median Kendall τ_b = 0.84 vs brittleness, ~70 %
material reversals), which a *top-pick-only* protocol cannot observe by construction. H3 measures
whether the *winner* generalizes; H1 measures whether the *ordering* differs. Both hold.

## Honest limitation and next step

On this candidate population the top-pick out-of-sample comparison is largely degenerate: the
candidates are all midpoint-feasible, so a zero-test-violation solution almost always exists and most
measures find it (ties), while NVDIC has no signal at all. A more discriminating out-of-sample test
would add **midpoint-infeasible** candidates (where measures genuinely disagree on out-of-sample risk
and NVDIC's violation degree is non-zero); that is the recommended extension before H3 is leaned on as
the "strongest evidence." As it stands, H3 supports the modest but real claim that **selecting by η is
out-of-sample-safe — never worse than any competitor, and better than the chance and feasibility
selectors** — while the decisive non-redundancy evidence remains H1.
