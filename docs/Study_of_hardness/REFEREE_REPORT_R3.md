> Self-generated adversarial review, written to stress-test this
> manuscript before submission. This is not correspondence from any
> journal, editor, or named referee.

# Referee Report — Third Round

**Manuscript:** *Hardness in LP: Formulation, Properties, and Implications for Robust Optimization*
(working-tree revision of June 11, 2026)

**Recommendation: Accept.**

All items of the second-round report are resolved, and resolved in substance rather than wording. I
verified each against the manuscript and the committed artifacts, re-ran the authors' new table gate
myself, and found nothing remaining that rises above copy-editing.

## Disposition of the second-round items

**II.A (stale Table 8).** Fixed at the root. The table is now emitted from the committed artifact
(`make_tables.py`), its values match `case_cvrp_suite.json` (verified cell by cell), the caption
correctly defines *n* as scored *instances* with the pool floor documented, and the attempted
full-instance tier appears as its own row. Beyond the fix, the authors implemented the structural
remedy I suggested as Q1: `tests/test_tables.py` regenerates every manuscript table from the
committed results in `--check` mode and fails CI on divergence. I ran it; it passes. This closes the
entire text-vs-table failure class that produced both the R1 Block-B and R2 Table-8 defects.

**II.B (microgrid headline).** Fixed. §6.6 now states the conditioning explicitly (correlations on
the five weakly feasible plans, full seven-plan values in parentheses), reports both oracles, and
states the reversal plainly: under the rate oracle brittleness is the best tracker (ρ = 1.00; 0.99)
and its pick is the rate-minimal plan, while η's pick minimizes expected shortfall at equal cost. The
section now reads as an instance of the paper's own "two numbers, two questions" doctrine — which is
what I hoped the honest version would become.

**II.C (oracle asymmetry).** Fixed, and this is the revision's most consequential change. The
magnitude-oracle table is printed beside the rate-oracle table; the bullet "No measure leads both
oracle families" concedes first place under magnitude to the chance quantile (0.955–0.978) and second
to brittleness, notes that the magnitude family is the natural target for a severity measure, and
replaces the dominance claim with a defensible composite (η_w and chance are the only measures in the
top three of every column under both families; η_w has the higher worst-column median, 0.870 vs
0.862, and is evaluated exactly where chance requires sampling). The empirical case now rests
explicitly on calibration, exact evaluation, and rankability — not validity dominance. The graceful-
degradation bullet even concedes that measure-free brittleness tracks magnitude better under
misspecification. This is the right resolution.

**II.D (Table 3 claims).** Fixed: three decimals throughout; the exact tie with the chance quantile
under the peaked truncated normal is reported and explained (discrete τ_b grid on ~22-candidate
pools); the margin claim is now column-accurate ("0.02–0.04 in four of six columns, narrows to 0.008,
vanishes under the peaked truncated normal"); adversarial columns now visibly differ at the printed
precision.

**II.E (Γ ≡ RRF).** Fixed. The Γ scorer was recomputed (artifact values now differ from RRF where
they should: 0.0208 vs 0.0108 at the half-solar mix, matching the text), and the text delimits the
relationship: coincidence on corner and nominally infeasible plans, divergence on mixed plans, with
the column flagged as a budgeted feasibility margin rather than a fully independent competitor.

**II.F (minors).** All addressed: Table 2's caption scopes the rejection to the feasible-pool
protocol and points to the mixed-pool non-rejections; "seven baselines" throughout; the abstract now
claims mechanization of "the complementarity half of the mean-violation identity" (matching the Agda
file's own scope note); Table 5's constant existence-rate columns were replaced by the share of
strongly feasible pool candidates, so the calibration erosion is now visible in a printed number; the
sign test discloses its 16 cells and the mixed-pool count (466); the aggregated engine's weaker
frontier tracking (0.60; 0.86) is reported next to the weighted engine's; the figure label's
proposition-number drift is gone ("signed-law setting").

## Remaining (copy-editing only; no further review needed)

1. §6.6 legacy-panel parenthesis: "both dropping to 0.97 only under the rate oracle on the full
   five-plan panel" — "full" is harmless here (the legacy panel has exactly five plans) but reads as
   a contrast with a larger panel that doesn't exist; consider "on that five-plan panel."
2. Consider one sentence in §6.2 noting that the per-instance pool size for the grid experiments
   (median ≈ 22) differs from the CVRP pools (29–43), since both are described near "pool" language.
3. The build log shows only standard package warnings; no action needed.

## Closing assessment

Across three rounds this manuscript went from overclaiming a simple object to stating it plainly and
then defending a narrower, true claim with unusual rigor: a calibrated, exactly computable,
property-rich normalization of the integrated-chance-constraint functional, with every printed number
regenerated and now mechanically guarded against drift from its artifact. The empirical narrative
survives its own adversarial tables — the chance quantile's magnitude-oracle win and brittleness's
rate-oracle microgrid win are printed, not hidden. That is rarer than it should be. I recommend
acceptance and have no further requests.

*Verification notes: Table 8 cells checked against `case_cvrp_suite.json`; head-to-head tables against
`h4_head_to_head.json` (rate and magnitude blocks); microgrid frontier and Γ/RRF values against the
regenerated `case_microgrid.json`; `python experiments/make_tables.py --check` run directly — all
tables report `ok`; `tests/test_tables.py` inspected; build log inspected (no errors).*
