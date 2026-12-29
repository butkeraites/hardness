# Hardness: Paper Plan, Structure, and Experimental Design

**A continuous robustness measure for linear programs under interval uncertainty**
Butkeraites, Salles Neto, Lodwick — planning document (June 2026)

> **Correction, 2026-12-29.** This plan presents hardness as new and unpublished. Brittleness, the
> aggregated form, and the endpoint η = 1 come from the doctoral thesis (Butkeraites 2021, ITA/UNIFESP,
> §4.2: Eqs. 4.11–4.14, Theorem 4.7, Corollary 4.1, Theorem 4.9). New in this paper: the per-constraint and
> weighted forms, the closed-form evaluation, the optimization theory, the Lean proofs, and the
> computational study of the paper (the thesis had already tested the measure on the farmer's problem).
> The paper has a single author, Renan Butkeraites; the list of names above is from the planning stage. The text below is kept as written in June 2026.

Target venue: **OR journal (EJOR / Computers & Operations Research)**.
Decisions driving this plan: restructure the existing A–E draft into a publication-ready paper; design the experimental protocol now (execute later); frame for an operations-research audience.

---

## 1. The one-sentence contribution

We propose **hardness** η(x) ∈ [0,1], a continuous, normalized, weightable robustness score for a *given solution* of a linear program under *interval* uncertainty, defined as the brittleness-normalized integral of each constraint's violation CDF and computable in closed form via the generalized Irwin–Hall distribution; it is the continuous refinement of the binary weak/strong-feasibility dichotomy of interval linear programming.

The paper must make this claim and then defend three things, in order of referee importance:

1. **It is not redundant.** η produces decision-relevant orderings of solutions that established measures cannot reproduce (the central empirical burden).
2. **It is characterized, not just defined.** A small set of axioms/properties pins η down (boundedness, monotonicity in uncertainty, affine invariance, continuity, recovery of weak/strong feasibility at the limits).
3. **It is computable.** Exact closed form, honest complexity (exponential in the number of random terms per constraint K and in the number of constraints m for the aggregated form), and a Monte-Carlo approximation that provably tracks the exact value.

---

## 2. Positioning against the literature (what referees will check)

The literature search found the exact construction is **unpublished**, but the neighborhood is occupied. The paper must confront each neighbor explicitly — a conceptual contrast *and*, where possible, an experiment.

| Neighbor | What it is | How η differs | Action in paper |
|---|---|---|---|
| **NVDIC** — normalized violation degree of interval constraint (Cheng, Liu, Tang & Tan, *Computers & Structures* 182:41–54, 2017) | A [0,1] violation degree built from the **center and halfwidth** of each interval constraint function, aggregated into a *Total NVDIC* and used with "preferential guidelines" to directly sort candidate designs (driving an outer NSGA over inner Kriging+GA interval bounds) | η integrates the *distribution* of the violation (CDF), not just a center/halfwidth summary of the worst-case interval — it carries probabilistic content over the uncertainty set, and is a smooth score rather than a discrete preferential-sort rule | **Closest threat.** Cite head-on; add a divergence experiment (§5, H1) showing η reorders solutions NVDIC ties. Author list now **verified** (Cheng et al.) |
| **bw-robustness** — Roy (*EJOR* 200:629–638, 2010); extended by Gabrel, Murat & Wu (*Ann. Oper. Res.* 207:97–120, 2013) | Maximize the count (or proportion) of scenarios whose value meets a decision-maker target boundary *b*, subject to a guaranteed floor *w* no scenario may breach; Gabrel et al. extend it from discrete scenarios to the **interval/continuous model** and to general LPs with uncertain coefficients (MILP formulation, NP-hard) | η integrates the *whole* violation CDF into a parameter-free normalized [0,1] score, where bw counts scenarios against two DM-set thresholds (b,w); η is per-solution and closed-form, where bw needs an NP-hard MILP solve | Cite as the scenario-counting robustness lineage and the conceptual origin of "interval-model robustness scoring"; contrast "integral of CDF" vs. "thresholded scenario count", and η's closed form vs. their NP-hardness. Roy's FR–RLC framing also seeds the Introduction motivation |
| **Radius of Robust Feasibility (RRF)** — Goberna, Jeyakumar, Li, Vicente-Pérez (*EJOR* 296(3):749–763, 2022, survey) | Largest uncertainty-set size that still guarantees robust feasibility | RRF is *problem-level* and binary at the threshold; η is *solution-level* and continuous | Cite as the established scalar measure; correlate with η (§5, H2) and show η resolves within RRF ties |
| **Weak/strong feasibility** — Hladík (2025), *Interval Linear Programming and Extensions*, Springer SOIA 208; Garajová, Hladík, Rada (*Soft Computing* 29(7):3691–3704, 2025) | Binary: feasible for *some* vs. *every* realization | η interpolates continuously between the two classes | Frame as the **baseline η refines** (this is your cleanest positioning sentence). Hladík's group is your likely reviewer pool |
| **Chance-constrained feasibility** — Nemirovski & Shapiro (*SIAM J. Optim.*); Ben-Tal, El Ghaoui, Nemirovski (2009) | Feasibility w.p. ≥ 1−ε: a *single quantile* of the violation CDF | η integrates the *whole* CDF rather than one level set | One-line theoretical contrast: "η = ∫ of the CDF vs. chance constraint = single CDF level set" |
| **Price of robustness / Γ-robustness** — Bertsimas & Sim (*Oper. Res.* 52(1):35–53, 2004) | Objective cost of immunization at budget Γ | A cost/parameter trade-off, not a [0,1] feasibility-robustness score | Already in the draft (Block C). Keep the "orthogonal, not redundant" scatter |
| **Norm-based LP sensitivity** — Hladík (*CEJOR* 33(3):661–677, 2025; *OMS* 39(5):1168–1184, 2024) | Maximal data perturbation (in a norm) preserving an optimal basis | Threshold-on-perturbation, optimality-preserving — not a violation-distribution score | Cite to show awareness of the most recent same-community work |
| **Irwin–Hall / sum of uniforms** — Irwin (1927), Hall (1927); Marengo et al. (2017) geometric derivation | Closed-form CDF of a sum of independent uniforms via inclusion–exclusion | Standard machinery; novel *application* to LP robustness scoring | Attribute correctly as "generalized Irwin–Hall" (non-identical widths); cite the textbook derivation |

**Verification status (resolved June 2026, from the source PDFs in `docs/Papers/`):** ✓ NVDIC authorship is **Cheng, Liu, Tang & Tan** (`10.1016/j.compstruc.2016.10.010`, *Computers & Structures* 182:41–54, 2017). ✓ Roy bw-robustness is *EJOR* 200:629–638 (2010), DOI `10.1016/j.ejor.2008.12.036`. ✓ The bw-robustness extension is **Gabrel, Murat & Wu** (not "Lei" — Lei Wu is the third author's full name), *Ann. Oper. Res.* 207:97–120 (2013), DOI `10.1007/s10479-011-1004-2`. No outstanding citation verifications.

**Novelty verdict to state plainly in the paper:** the distributional-integral mechanism (generalized Irwin–Hall applied to LP robustness scoring) is the genuinely fresh element; sum-of-uniforms distributions are textbook but unused for this purpose.

---

## 3. Recommended paper structure (EJOR/C&OR-ready)

This collapses the A–E block narrative into the standard "new-measure methods paper" arc. The block content maps onto the new sections (mapping noted in italics), so little is wasted — it is reorganized for a reviewer who expects definition → properties → computation → comparison → evidence.

**Title.** *Hardness: a continuous robustness measure for linear programs under interval uncertainty.*

**Abstract.** Gap (binary feasibility / over-conservative worst case) → measure (η, closed form) → properties → evidence that η is non-redundant and decision-relevant → limitations. ~200 words, no block jargon.

**1. Introduction.**
Motivate with the binary weak/strong-feasibility gap and worst-case conservatism. State the contribution as the one-sentence claim (§1 above). End with an explicit, numbered list of contributions and a paper roadmap. *(From current Introduction; trim the long survey — move detail into §2.)*

**2. Background and related work.**
Interval LP and weak/strong feasibility (Hladík 2025 as anchor); robustness measures (RRF, Γ/price of robustness, regret, chance constraints, NVDIC). Close with a short "positioning" paragraph and ideally a comparison table like §2 here. *(From current Introduction + Block C comparison.)*

**3. The hardness measure.**
3.1 OPUU framework and the interval LP family. 3.2 Brittleness β_j(x) (worst-case violation). 3.3 Definition of η(x), weighted and aggregated forms; interpretation as a normalized average of CDF values. *(From Preliminaries + Brittleness/Hardness subsections.)*

**4. Analytical properties (axioms).**
Boundedness (η ∈ [0,1]); recovery of feasibility classes (η→1 strong, η→0 fully infeasible); monotonicity in uncertainty width (V₁⊂V₂ ⇒ η decreases); affine invariance; continuity in the data. State each as a numbered Proposition **with a proof or proof sketch** — the current draft asserts these as bullet points; for an OR journal they should be theorems. *(From Block C; upgrade rigor.)*

**5. Closed-form computation.**
5.1 Violation distribution as generalized Irwin–Hall; support, CDF, breakpoints, moments. 5.2 Weighted closed form. 5.3 Aggregated closed form (CDF of S = Σ Z_j⁺). 5.4 **Complexity** (exponential in K and m) and numerical stability (sorting ranges; catastrophic-cancellation note). 5.5 Monte-Carlo estimator and its agreement with the exact value (bootstrap CIs). *(From Analytical Formulation + the two implementations.)*

**6. Computational study.**
The evidence section — see the experimental design in §4–5 below. Reorganize current Blocks A/B/D results to serve the hypotheses, not the block numbering. Lead with the **divergence / non-redundancy** result (most persuasive), then correlation structure, then the complexity/runtime relationship, then a case study.

**7. Discussion and limitations.**
Where η helps and where it does not; honest cost; relation to possibility theory (optional, if leaning toward Lodwick's audience); threats to validity.

**8. Conclusion and future work.** *(From Block E; condense.)*

**Appendices.** Proofs; derivation of the aggregated CDF; reproducibility (seeds, solver versions, the `hardness` service/repo).

> Note on scope for a first paper: Blocks framed around *computational complexity prediction* (current Block D — η as a predictor of solver runtime) are a **separate, weaker claim** than the robustness claim and invite a different referee debate. Recommend demoting runtime-correlation to a short subsection or holding it for a follow-up, so the core robustness contribution is not diluted.

---

## 4. Experimental design — overarching logic

The single question the experiments must answer: **does η carry decision-relevant information that existing measures do not?** Everything is organized as falsifiable hypotheses with an explicit "what result would sink the claim." This is what an EJOR/C&OR referee looks for, and it directly serves your "support or disprove relevance" goal.

**Falsification framing (state this in the paper).** η is *relevant* iff it is (a) not a monotone transform of an existing scalar, and (b) better at ranking solutions by realized robustness out-of-sample. If η is always rank-equivalent to brittleness β or to RRF, the measure adds nothing and the paper should say so.

### Baselines every solution is scored against
1. **Brittleness** β(x) (worst-case violation, aggregated) — the degenerate "worst-case only" competitor.
2. **NVDIC** — normalized worst-case interval violation degree (reimplement from the 2017 definition).
3. **Radius of robust feasibility (RRF)** — per-instance, plus a per-solution feasibility-margin analogue.
4. **Chance-constraint feasibility** at fixed ε ∈ {0.01, 0.05, 0.10} — the single-quantile competitor.
4b. **bw-robustness** (Roy 2010; Gabrel–Murat–Wu 2013) — the scenario-counting competitor: fraction of sampled realizations meeting a target boundary b subject to a guaranteed floor w. Sweep a few (b,w) pairs; the contrast is "thresholded scenario count" vs. η's "integral of the violation CDF."
5. **Weak/strong label** — the binary baseline (from the Garajová et al. pipeline already in the draft).
6. **Empirical robustness (ground truth)** — Monte-Carlo realized violation rate / expected violation magnitude over the uncertainty set; this is the *target* the measures are judged against, not a competitor.

### Instance families
- Synthetic interval LPs (continuous and 0–1), varying n, m, density, and interval width δ ∈ {1%, 5%, 10%, 20%, 30%} — extend the generator already in the draft.
- Both **rim** (uncertain RHS only) and **general** (uncertain matrix) cases.
- At least one **real/worked application** (the farmer / plantation-vs-acquisition instances already in `hardness_fechado.py`) for the case study.
- Fixed seeds; CBC via PuLP for the LP/MIP side; the repo's `hardness_fechado` / `hardness_com_sampling` for scoring.

---

## 5. Experimental design — hypotheses and protocols

**H1 — Non-redundancy / divergence (the headline result).**
*Claim:* η orders solutions differently from each baseline on a non-trivial fraction of instances.
*Protocol:* for each instance, rank all feasible solutions by η and by each baseline; report rank correlation (Kendall τ, Spearman ρ) distributions across instances. Identify and showcase concrete instances where η and NVDIC/RRF **disagree on the top-ranked solution**.
*Supports relevance if:* correlations are well below 1 and disagreements are frequent and interpretable.
*Disproves relevance if:* η is ≈ rank-equivalent (τ ≈ 1) to brittleness or NVDIC everywhere → η is a relabeling.

**H2 — Correlation structure (where η agrees vs. adds resolution).**
*Claim:* η correlates positively with RRF and empirical robustness where expected, but resolves *within* their ties.
*Protocol:* Pearson/Spearman of η vs. RRF, vs. empirical violation rate, vs. weak/strong label; condition on strong-feasible-only and weak-feasible-only subsets to show η discriminates inside each class.
*Supports relevance if:* η separates solutions that share an identical baseline value/label.

**H3 — Out-of-sample predictive validity (the strongest possible evidence).**
*Claim:* choosing the η-best solution yields better realized robustness than choosing the baseline-best, under sampled realizations not used to compute the scores.
*Protocol:* train/test split of the uncertainty set; rank by each measure on "train" scenarios (or on the closed form), evaluate realized violation frequency/magnitude on held-out "test" scenarios; compare η-best vs. NVDIC-best vs. RRF-best vs. chance-ε-best. Repeat across instances; report win rates and effect sizes with CIs.
*Supports relevance if:* η-best wins materially and significantly on realized robustness.
*Disproves relevance if:* η-best is indistinguishable from or worse than the baselines out-of-sample.

**H4 — Axiom verification (theory ↔ implementation agreement).**
*Protocol:* numerically verify monotonicity in δ, affine invariance, and η→1 / η→0 limits on random instances; confirm the closed-form value matches the Monte-Carlo estimator within bootstrap CIs (exercise both implementations against each other — they share no code, so agreement is a strong correctness check).
*Supports relevance if:* properties hold numerically and the two engines agree.

**H5 — Computational behavior (honest scalability).**
*Protocol:* measure closed-form cost vs. K and m (confirm the predicted exponential blow-up); measure Monte-Carlo cost and accuracy vs. sample size; report the crossover where sampling is the only viable route.
*Supports relevance if:* η is cheap in the weighted/per-constraint regime and the sampling fallback is accurate and scalable. *(This subsumes the old Block D framing without overclaiming runtime prediction.)*

**H6 — Weight sensitivity / decision-maker preference.**
*Protocol:* vary the constraint weights p_j; show η-induced orderings change coherently and that the weighting is what lets η encode preferences the unweighted baselines cannot.

### Metrics summary
Rank correlations (Kendall τ, Spearman ρ); top-1 / top-k agreement rates; out-of-sample realized violation frequency and expected magnitude; win rates with bootstrap CIs; wall-clock and node counts; closed-form vs. Monte-Carlo gap.

### Statistical hygiene (referees will look)
Fixed seeds and released configs; multiple instances per cell (≥ 30) for distributional claims; report CIs not just point estimates; correct for multiple comparisons where many cells are tested; pre-register the falsification thresholds (e.g., "η is redundant if median τ vs. NVDIC > 0.95").

---

## 6. Risks and how the plan pre-empts them

- **Redundancy with NVDIC** → H1 divergence experiment + explicit conceptual contrast (distribution integral vs. worst-case bound).
- **"Just a transform of brittleness"** → condition analyses on equal-β subsets (H2); show η separates equal-brittleness solutions.
- **Reviewer from Hladík's group** → cite the 2025 monograph as the refined baseline; cite the 2024–2025 norm-sensitivity papers.
- **Tractability objection** → H5 honest complexity + validated sampling fallback.
- **"Why uniform / independent?"** → justify as the max-entropy / no-further-information choice; note in limitations that correlated or non-uniform priors are an extension.

---

## 7. Concrete next steps

1. ~~Confirm the two unverified citations~~ **Done (June 2026):** NVDIC = Cheng et al. (2017); Roy (2010) = *EJOR* 200; Gabrel, Murat & Wu (2013) = *Ann. Oper. Res.* 207. Next: add a bw-robustness scorer to the baseline set (§4) so H1/H3 contrast against the scenario-counting criterion, not just NVDIC/RRF.
2. Upgrade the Block C property bullets into proved Propositions (§4 of the new structure).
3. Implement the four baselines (NVDIC, RRF margin, chance-ε, brittleness) as scorers alongside the existing `hardness_*` modules.
4. Extend the instance generator to log per-solution baseline scores + empirical (Monte-Carlo) ground truth.
5. Run H1 first — it is the make-or-break, non-redundancy result.
6. Reorganize the manuscript into §1–8 above; lead the computational study with H1.

---

### Reference shortlist (verified unless flagged)

- Hladík, M. (2025). *Interval Linear Programming and Extensions*. Springer SOIA 208. doi:10.1007/978-3-031-85096-7
- Garajová, E., Hladík, M., Rada, M. (2025). 0–1 linear programming under interval uncertainty. *Soft Computing* 29(7):3691–3704. doi:10.1007/s00500-025-10625-9
- Goberna, Jeyakumar, Li, Vicente-Pérez (2022). The radius of robust feasibility… A survey and recent developments. *EJOR* 296(3):749–763.
- Roy, B. (2010). Robustness in operational research and decision aiding: A multi-faceted issue. *EJOR* 200(3):629–638. doi:10.1016/j.ejor.2008.12.036 — **verified**; source of the FR–RLC framing and the (b,w) robustness measures.
- Gabrel, V., Murat, C., Wu, L. (2013). New models for the robust shortest path problem: complexity, resolution and generalization. *Ann. Oper. Res.* 207(1):97–120. doi:10.1007/s10479-011-1004-2 — **verified**; extends bw-robustness to the interval/continuous model and general LPs.
- Bertsimas, D., Sim, M. (2004). The Price of Robustness. *Oper. Res.* 52(1):35–53. doi:10.1287/opre.1030.0065
- Kalai, Lamboray, Vanderpooten (2012). Lexicographic α-robustness. *EJOR* 220(3):722–728.
- Ben-Tal, El Ghaoui, Nemirovski (2009). *Robust Optimization*. Princeton Univ. Press.
- Nemirovski, A., Shapiro, A. Convex Approximations of Chance Constrained Programs. *SIAM J. Optim.*
- Hladík, M. (2025). Global sensitivity analysis and robustness in LP using different norms. *CEJOR* 33(3):661–677. doi:10.1007/s10100-025-00960-5
- Cheng, J., Liu, Z., Tang, M., Tan, J. (2017). Robust optimization of uncertain structures based on normalized violation degree of interval constraint. *Computers & Structures* 182:41–54. doi:10.1016/j.compstruc.2016.10.010 — **verified** (authorship confirmed from source PDF).
- Marengo et al. (2017). A Geometric Derivation of the Irwin–Hall Distribution. *Int. J. Math. Math. Sci.* doi:10.1155/2017/3571419
- Irwin (1927); Hall (1927) — original uniform-sum distribution.
