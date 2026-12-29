> Self-generated adversarial review, written to stress-test this
> manuscript before submission. This is not correspondence from any
> journal, editor, or named referee.

> **Note, 2026-12-29.** This report is about a June 2026 version of the manuscript and is kept as history. The normalization by
> the worst case is not new in this paper: it comes from the doctoral thesis (Butkeraites 2021, §4.2), which the
> paper now cites.

# Referee Report — Second Round

**Manuscript:** *Hardness in LP: Formulation, Properties, and Implications for Robust Optimization* (revision of June 10, 2026, 51 pp.)

**Recommendation: Revise (one more round).**
The revision is unusually responsive: every major point of the first report is addressed, several with
more rigor than requested, and the paper is now a serious, honest piece of work. What remains is one
class of problem the authors have already been burned by once — **printed tables and printed prose
disagreeing with each other and with the committed artifacts** — plus one substantive reporting
asymmetry in the empirical study that affects the headline claim. All remaining issues are fixable from
artifacts the authors have already committed; none requires new mathematics or new experiments.

---

## Part I — Resolution of the first-round points

I verified the revision against the companion repository (artifacts, scripts, Agda development) and
recomputed key numbers independently. Status of the ten majors from round 1:

1. **Framing (η is a normalized truncated mean).** Resolved decisively — the identity is now in the
   abstract, the introduction, and Definition-adjacent (Lemma 1 in §3.4), with the two-numbers
   dependence stated on p. 2. The "narrow novelty" framing of §2.5 is exactly right.
2. **ICC and the violation-magnitude family.** Resolved — §2.2 places ICC (Klein Haneveld 1986; Klein
   Haneveld & van der Vlerk 2006) as the nearest relative, adds GRC (Ben-Tal–Boyd–Nemirovski 2006) and
   light robustness (Fischetti–Monaci 2009), and the abstract concedes "one minus a normalized ICC."
3. **Reference-measure tension and ground-truth circularity.** Resolved in design: Definition 1
   declares the measure inside the definition; §3.4 names the tension; H4 evaluates all measures under
   misspecified oracles (truncated normals, copulas, adversarial mixtures); the tautological cell
   (η_agg × uniform magnitude) is flagged and excluded. See Part II.C for a residual reporting problem.
4. **Complexity narrative.** Resolved and improved: the three-problem separation (Prop. 1 / Cor. 1 /
   Thm. 1 + Table 1), the #P-hardness attribution (Dyer–Frieze 1988; Hanasusanto–Kuhn–Wiesemann 2016 —
   the latter is exactly on point for E[Z⁺] under uniform ξ), and the CVRP study recomputed through the
   exact O(m) path with the sampling estimator demoted to cross-check (max |Δ| ≤ 0.008 on Set A). The
   full-instance tier (m = 1119, 85 ms exact evaluation; pool construction infeasible) is honest.
5. **Block-B contradiction.** Resolved the right way: stratification by sign(μ_j), a fixed-solutions
   sweep that is exactly the setting of Prop. 4, and both signed directions confirmed empirically.
   Turning the v1 bug into a confirmation of the theory is the best available outcome.
6. **Missing head-to-head.** Added (Tables 3–4); artifact-verified (h4_head_to_head.json,
   h3_oos.json: brittleness 0/169/0 ties; never-worse flags true under all oracles). See II.C/II.D.
7. **Case-study confounds.** Iso-cost frontier with cost as an explicit (non-ranking) competitor;
   legacy panel retained with the confound named — good. CVRP pools enlarged (29–43 routes). See
   II.A/II.B for what the printed tables still get wrong.
8. **Interpretability of the scale.** §3.5 is excellent — the joint (η, Pr(violation)) reporting
   convention, with the 0.655/100% exhibit and the farmer 0.76/0.76 near-coincidence (both verified:
   η₃ ≈ 0.763, P ≈ 0.759).
9. **Weighted vs aggregated.** Resolved: the weighted form is declared primary in Definition 2; every
   claim names its engine; Prop. 4's statement now carries the explicit derivative, boundary case
   μ_j = 0, and strictness conditions (Remark 2).
10. **Formalization claim.** Scoped precisely in Appendix C (abstract interface, no concrete instance,
    degenerate models admitted); `Hardness/MeanViolation.agda` exists, is imported by `Everything.agda`
    (so the CI gate covers it), and its header honestly states that the Fubini/layer-cake step is *not*
    mechanized. One wording issue remains (II.F.3).

The farmer corrections deserve note: the revision fixes two errors in v1 that the first report missed
(the brittleness evaluated at the favorable rather than adverse extremes; the Example-2 support
U[20,110] → U[30,90]). Both corrected values verify (β = (0, 90, 1200); η₂ = 1/3; η₃ = 3/4 with
P = 1/2 under the interval model; overall η = 25/36).

---

## Part II — Remaining and new issues

### A. Table 8 is stale: it prints the previous version's numbers while the text quotes the new artifact (must fix)

The §6.7 prose describing the benchmark suite matches the committed artifact
(`case_cvrp_suite.json`): demand-regime divergence from brittleness ranging 0.41–0.80 with the maximum
≈ 0.80 on Golden (artifact: 0.7972), travel-time 0.26–0.45 (artifact: 0.259–0.455), NVDIC head-to-head
0.56–0.77 (artifact: 0.564–0.767), validity 0.50–0.72 / 0.29–0.45 (artifact: 0.502–0.716 /
0.290–0.449). **Table 8, however, reproduces the submitted version's medians verbatim** (0.47, 0.48,
0.54, 0.54, 0.60, 0.62, 0.65, 0.47, 0.40 under demand; 0.51/0.47 etc. under travel time) — e.g.
Augerat-A travel-time prints τ_b^β = 0.51 / τ_b^NVDIC = 0.47 where the regenerated artifact has
0.405 / 0.649. The table flatly contradicts the prose two paragraphs above it, exactly the v1 Block-B
failure mode in a new location. Additionally: (i) the caption still says "*n* is the number of scored
routes" — *n* matches the artifact's `n_scored` (instances), not routes (the pools are 29–43 routes);
(ii) the text says the full-instance tier "is reported as attempted in Table 8," but the table has no
such row (the artifact has the honest-failure entry; surface it). Regenerate the table from the
committed artifact via the same script that generates the prose numbers, and add a CI check that
manuscript tables match artifact hashes — the project clearly has the infrastructure for it.

### B. The microgrid headline correlations are not reproducible from the printed table and rest on two undisclosed choices (must fix)

§6.6 states: η_w "Spearman ρ = 0.90 against realized robustness, the highest of every measure on the
frontier"; brittleness ρ = 0.50; Γ ρ = 0.70. From Table 6's own seven rows I obtain:

| measure | vs shortfall rate | vs expected shortfall |
|---|---|---|
| η_w | 0.87 | **0.96** |
| brittleness | **0.98** | 0.82 |
| Γ | 0.88 | 0.87 |

None of the printed claims reproduce. Inspecting `case_microgrid.py` resolves the mystery: the
headline ρ is computed (i) **on the feasible-only subpool** (5 of the 7 plans) and (ii) **against the
expected-shortfall oracle only**. Neither restriction is stated in the manuscript. Worse, the
restrictions are outcome-relevant: on the full panel under the **rate** oracle, brittleness is the
best tracker (0.98), and its preferred plan (share_solar_0.17) is tied-best by realized shortfall rate
(0.49 vs 0.53 for η's pick) — so the sentence "η_w's top pick is the realized-safest plan" is true
under the magnitude oracle and **false under the rate oracle**. Required: state the subpool and the
oracle in the text; print both oracles (and ideally both pools) in Table 6 or its caption; and temper
the headline to what survives: η's pick minimizes expected shortfall at equal cost, while the
rate-minimal plan is brittleness's pick — which is itself a clean illustration of §3.5's "two numbers,
two questions" and would *strengthen* the section if reported as such.

### C. Oracle-selection asymmetry between §6.2 and §6.6 (substantive; affects the headline empirical claim)

Table 3 prints only the **violation-rate** oracle, under which η_w has the highest median in every
column. The committed artifact's magnitude companion (`mean_violation` block of
`h4_head_to_head.json`) tells a different story: under the uniform magnitude oracle the chance
quantile dominates (0.978), brittleness is second (0.920), and η_w is third (0.905); the pattern
persists under the misspecified magnitude oracles (e.g. truncated-normal-peaked: chance 0.955,
β 0.889, η_w 0.889). Meanwhile the microgrid section leads with the magnitude oracle, where η wins
(II.B). So each section currently reports the oracle family its preferred measure wins under. This is
almost certainly an artifact of drafting, not intent — the repository contains both tables — but a
referee cannot let it stand, particularly given the paper's own framing: §3.5 sells η as a
**normalized expected-severity** measure, which makes the magnitude oracle the more natural primary
target for η, and that is the oracle on which η_w does *not* lead. Required: print both oracle
families side by side in §6.2 (with the η_agg × uniform-magnitude cell flagged as tautological, as the
artifact already does), and rewrite the bullet "the weighted hardness attains the highest median in
every column" to the defensible composite claim — e.g., η_w is the only measure in the top group under
*both* oracle families and all misspecifications, where chance/brittleness each collapse on one side
(chance under rate on no instance? verify), and degenerate measures drop out entirely. If that
composite claim does not survive the data, the contribution narrative must shift further toward
calibration + rankability (where the evidence is strong) and away from validity dominance.

### D. Table 3 internal claims (must fix, small)

(i) "the lead persists in median in every column, by margins of 0.02–0.04": false as printed — in the
truncated-normal σ=w/6 column η_w and the chance quantile are *exactly* tied (artifact: both medians
0.87178, identical to machine precision — worth a sentence: on that oracle the two measures' rankings
evidently coincide instance-wise often), and the copula ρ=.9 margin is 0.01. (ii) The two adversarial
columns equal the uniform column to two decimals for every measure; either print three decimals or
explain why an ε-mass on the worst decile leaves every median unchanged (presumably the contamination
does not reorder violation rates). (iii) State in the caption that Γ's 24% non-ranking pools are
excluded from its medians.

### E. Γ and RRF appear to be the same number in the microgrid (clarify)

In `case_microgrid.json`, `gamma` equals `rrf` for every plan (e.g. 0.018727 for share_solar_0.00).
If the per-solution Γ protection level coincides with the radius of robust feasibility on this
two-constraint family (both reduce to the largest uniform inflation the solution absorbs?), then
Table 6's Γ column is the RRF under another name and §6.4's "Γ as a scored competitor" needs that
caveat; if they differ in general, say why they coincide here. As it stands a reader who opens the
artifact will conclude the panel double-counts one baseline.

### F. Minor items

1. **Table 2 caption** says categorically "all are rejected (Holm-corrected)" — true for the
   feasible-pool protocol it reports, but §6.2's own text (and `redundancy_decisions` in the artifact:
   brittleness p = 0.40, chance p = 0.40, medians 0.90/0.88) reports non-rejection on the mixed pools.
   Scope the caption ("feasible-pool protocol; see text for the mixed-pool decision").
2. **Contributions list** says "divergence from six baselines"; the panel now has seven (Γ was added).
3. **Abstract**: "Boundedness and the mean-violation identity are mechanized" — per
   `MeanViolation.agda`'s own header, what is mechanized is the complementarity form η + M = 1 given
   pointwise-complementary integrands; the layer-cake identification of M with E[Z⁺]/β (the actual
   content of Lemma 1) is explicitly not mechanized. Appendix C states this precisely; the abstract
   should say "the complementarity half of the mean-violation identity."
4. **Table 5**: the weak/strong columns are 1.00 in every row, so they carry no information in print;
   the §6.1 calibration claim ("strong feasibility erodes as δ grows") is not visible in any printed
   number. Either print a grid slice where erosion is visible or drop the columns.
5. §6.2 protocol: "exact one-sided binomial sign test at the grid-cell level" — state the number of
   cells (the p-values 1.5e-5 and 0.40 in the artifact imply ~16 cells; say so), since power at the
   cell level is the relevant caveat.
6. §6.7 says "between 29 and 43 distinct routes per instance (median 41)" while the H4 config records
   `pool_size_median 22.5` for the grid experiment — different pools, fine, but consider reporting
   pool-size medians once, consistently, in one place.
7. The microgrid Spearman for η_agg (0.6 in the artifact's headline) is not mentioned; since the
   aggregated engine is the one used at scale in §6.7, its weaker tracking on the frontier (0.60 vs
   0.90) deserves one sentence.
8. Typo-level: "Proposal. This paper proposes hardness, and states plainly what it is" — the comma
   splice reads oddly as an opener; Fig. 2 legend says "Prop. 3 setting" where the text refers to
   Prop. 4; check proposition numbering drift between figure assets and text.

---

## Part III — Assessment

The revision converts a paper that oversold a simple object into a paper that states a simple object
plainly and then earns its keep on calibration, exact evaluation with correctly attributed complexity,
a genuinely interesting signed monotonicity law (now confirmed empirically in both directions), and an
unusually transparent empirical apparatus. The remaining defects are concentrated in the last mile
between artifacts and manuscript: one stale table (II.A), one undisclosed conditioning (II.B), one
asymmetric oracle presentation (II.C), and a handful of caption-level reconciliations. Because II.C
touches the headline empirical claim, I cannot recommend acceptance as-is; because every fix is
mechanical given the committed artifacts, I expect the next round to be short.

**Questions for the authors**

1. Regenerate Table 8 from `case_cvrp_suite.json` and confirm no other manuscript table is stale
   relative to its artifact (consider a CI gate that diffs manuscript tables against script output).
2. For §6.6: report (η_w, β, Γ) Spearman under both oracles on both pools, and state in the text which
   plan is best under each oracle.
3. For §6.2: print the magnitude-oracle companion table and defend (or appropriately weaken) the
   "highest median in every column" claim in light of the chance quantile's 0.96–0.98 there.
4. Is Γ ≡ RRF on the microgrid family? If yes, say so; if no, explain the identical values in the
   artifact.
5. Confirm the number of grid cells behind the sign test and that 169 instances / ~16 cells is the
   intended exchangeability unit for both protocols.

*Verification notes: all artifact claims above were checked directly against the companion repository
(`experiments/results/*.json`, `experiments/case_microgrid.py`, `formal/`). Independently recomputed:
farmer η₂ = 1/3, η₃ = 3/4 (interval model) and η₃ ≈ 0.763 with P(Z₃>0) ≈ 0.759 (composite model);
Table 6 Spearman values under both oracles (table above); suite ranges quoted in §6.7 prose against
`case_cvrp_suite.json` (match); Table 8 against the same artifact (mismatch); H4/H3 headline numbers
(match); `Everything.agda` imports `Hardness.MeanViolation` (CI gate covers it).*
