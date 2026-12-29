# Claims ledger and referee closure table (revision R1, Epic E8)

Two registers. **Part 1** is the wording ledger: every flagged sentence of the submitted
manuscript and what replaced it (CI-enforced by `tools/claims_lint.py`). **Part 2** is the
point-by-point closure table: every referee point (12 Major, 11 Minor, 5 Questions) mapped to the
diff/artifact that answers it, or an explicit *declined-with-reason*. Line references are to the
revised `main.tex` unless marked (sub) = submitted version.

## Part 1 — wording ledger (banned literals enforced in CI)

| # | Flagged (sub) | Replacement (revised) |
|---|---|---|
| 1 | "integrates the **entire distribution**" (abstract, §1, §2, conclusion) | "hardness is the expected positive constraint violation, normalized by its worst case, under a uniform reference measure — equivalently one minus a normalized integrated chance constraint"; novelty narrowed to (a) brittleness normalization/[0,1] calibration, (b) exact piecewise-polynomial evaluation, (c) the property suite incl. the **signed** width-monotonicity law |
| 2 | "is monotone in the uncertainty width" (abstract, unqualified) | signed width-monotonicity claimed for the **weighted** form (primary engine, p_j = 1/m) under nominal feasibility (μ_j ≤ 0), with the sign flipping for μ_j > 0; the aggregated variant explicitly **not** width-monotone (Remark, §5) |
| 3 | "the proofs are **machine-checked** in a companion formalization" | "boundedness and the mean-violation identity are mechanized in a zero-postulate Agda development against an explicitly axiomatized integration interface; all remaining propositions are verified numerically by a seeded executable cross-check harness" (+ precise scope paragraph in the reproducibility appendix; `formal/POSTULATES.md` is ground truth) |
| 4 | "pre-registered" (7 sites) | "analysis plan" (committed before runs; repository-timestamped, not third-party registered); file renamed `experiments/ANALYSIS_PLAN.md` |
| 5 | "Hardness **decreases monotonically** as δ grows" + caption (vs. its own rising table) | §6.3 rebuilt: pools stratified by sign(μ_j); feasible stratum non-increasing in **all** cells, μ⁺ stratum strictly increasing in **all** fixed-x cells — empirical confirmation of Prop. 3's signed law; table/figure regenerated from a committed script (`block_b.py`) and `\input` from generated artifacts |
| 6 | "five capacity plans of **essentially equal cost**" (costs 50.5–56.2) | the spread and the cost-confound are stated verbatim (rank-by-spend ρ = 1.00 on that panel); the primary panel is a genuine **iso-cost frontier** with cost as an explicit (non-ranking) competitor |
| 7 | "η is **never worse than any baseline** at selecting a single robust solution" (unsupported) | table-backed, protocol-scoped statement: at top-pick selection, η's pick never under-performed any baseline's pick under any of the seven evaluation oracles (W/T/L table `tab:h3oos`, zero losses); explicitly "an observation about these experiments, not a dominance theorem" |
| 8 | chance quantile "the nearest of all" at τ_b = 0.82 | corrected: least divergent are brittleness (0.84) and the chance quantile (0.82) |
| 9 | "the aggregated closed form (cost 2^m over m ≈ 100) is intractable" (×2) | retracted: η_agg = 1 − ΣE[Z_j⁺]/Σβ_j is O(m) by Lemma 1 + linearity (Cor. `cor:agg-linear`); CVRP computes it exactly, sampling kept as cross-check (proofs/09-complexity.md "What this corrects") |
| 10 | "The findings confirm…" (Block D) | Block D deleted; explicitly exploratory Discussion paragraph with the defined instance-level predictor and **both** numbers: raw Spearman ρ = −0.18 (p = 0.047) collapsing to partial ρ = −0.05 (p = 0.60) controlling (δ, density, m, n) — claim withdrawn |
| 11 | abstract counted NVDIC/RRF as "diverged from" where they were unrankable | "remains rankable where worst-case and center/half-width scores degenerate, and orders solutions differently from worst-case brittleness where both rank"; degeneracy reported as non-ranking fractions, never scored as agreement |
| 12 | "for every feasible x" (props) vs. infeasible plans scored in §6 | properties stated "for every x ≥ 0" (feasibility never used in the proofs; μ_j > 0 **is** the nominally-infeasible case Prop. 3 covers) |
| 13 | "70% material pairwise reversal" (undefined) | formal definition in the analysis plan (baseline margin > 1% of in-pool range AND η margin > 0.01); regenerated value 60% of mixed-pool instances; the informal 70% noted as superseded |

## Part 2 — referee closure table

### Major comments

| Point | Resolution | Where |
|---|---|---|
| **M1** Lemma 1 contradicts "entire distribution" framing | Reframed exactly as the referee prescribes: η IS the expected positive violation normalized by the worst case under a declared reference measure; Lemma 1 (MVI) moved to §3 (~p. 6) with the two-number-sufficiency statement; abstract/intro/§2/conclusion rebuilt on the narrowed claims | abstract; §1; §3 (lem:mvi); ledger #1 |
| **M2** ICC and expected-violation prior work absent | §2 rebuilt with ICC first (Klein Haneveld 1986; Klein Haneveld & van der Vlerk 2006 — "constrain precisely E[Z⁺], the same functional hardness normalizes"), CVaR/SSD connection, GRC (Ben-Tal–Boyd–Nemirovski 2006), light robustness (Fischetti–Monaci 2009); explicit concession sentence; NVDIC demoted to additional comparator; abstract names ICC the nearest relative | §2.2, §2.5; 8 new bib entries |
| **M3** probabilistic commitment + circular ground truth | (i) reference measure declared in the definition itself (Def. 1) + modeling-choice paragraph (max-entropy device, tension named in §1); (ii) misspecification study: oracles from truncated normals, uniform-marginal factor copulas, adversarial mixtures — η's lead persists in every column with ≤ 0.04 degradation (tab:headtohead); (iii) η_DR variant named in §3, developed as future work in §7 | §3 Def. 1 + paragraph; §6.2; §7 |
| **M4** complexity narrative wrong by own Lemma 1 | O(m) aggregated engine landed (bit-identical to F_S path; farmer golden unchanged); §4 "Three computational problems": Θ(2^{K_j}) proposition, #P-hardness remark (Dyer–Frieze 1988 for F-evaluation; HKW 2016 for E[Z⁺], verified against the paper), O(m) corollary needing no cross-constraint independence, cost table; Theorem 1 demoted to compact statement + appendix; both 2^m claims retracted | hardness_fechado.py; §4.2; proofs/09-complexity.md; App. FS; ledger #9 |
| **M5** Block-B text contradicts its own table | Regenerated from a committed seeded script with sign(μ_j) stratification: the referee's hypothesis confirmed — the rise was driven by nominally infeasible candidates; feasible stratum non-increasing everywhere, μ⁺ stratum strictly rising in every fixed-x cell (the signed law, both directions); table is now a generated artifact (`\input`), killing the hand-transcription failure mode | §6.3; experiments/block_b.py; tables/tab_blockB.tex; ledger #5 |
| **M6** divergence ≠ superiority; decisive table missing | New head-to-head experiment (h4): τ_b(measure, ground truth) for **all** measures under uniform + 6 misspecified oracles; η_w highest median in **every** column, CI-separated from brittleness under the reference measure (0.912 [0.907, 0.919] vs 0.870 [0.842, 0.882]); W/T/L top-pick table (h3) under all oracles. Methodology fixed: (i) "analysis plan", not pre-registered; (ii) τ₀ = 0.95 interpreted (≤ 2.5% discordant pairs) + sensitivity at {0.90, 0.95, 0.99}; (iii) named test (exact binomial sign test at cell level, Holm); (iv) cluster (cell-blocked) bootstrap. Honest outcome reported: redundancy NOT rejected vs brittleness/chance on mixed pools — superiority carried by the head-to-head instead | §6.2; tab:headtohead, tab:h3oos; experiments/_stats.py, h4_head_to_head.py; ANALYSIS_PLAN.md |
| **M7** case-study confounds | Microgrid: iso-cost frontier primary panel (identical cost by construction; cost formally non-ranking); η_w's pick = realized-best (ρ = 0.90 vs brittleness 0.50); legacy panel kept with rank-by-spend ρ = 1.00 printed verbatim. CVRP: pools enlarged (min 8, spectrum 13 + 30 perturbed objectives), pool-size-stratified τ reporting, full-instance (no-subsample) tier added, exact η_agg recomputed on every pool — suite re-run regenerates tab:cvrp-breadth (in progress at ledger time; numbers land via generated artifact). Abstract no longer counts unrankable measures as diverged-from | §6.5–§6.6; case_microgrid.py, case_cvrp.py; ledger #6, #11 |
| **M8** [0,1] interpretability never confronted | New §3 subsection "What a hardness value does and does not say": η is a magnitude statement, not a protection probability; joint (η, P(violation)) reporting recommended, and printed for the farmer constraints and the two illustrative-microgrid tables, not in the other results tables (engine exposes P(Z_j>0) = 1−F_j(0) as a first-class output); both referee exhibits worked: legacy plan η_w = 0.655 with 100% realized shortfall, and farmer η₃ ≈ 0.763 ≈ P(Z₃>0) ≈ 0.76 (coincidence flagged; interval model decouples them: 0.75 vs 0.50) | §3.4; §6 tables; engines |
| **M9** weighted vs aggregated unresolved | Weighted with default p_j = 1/m declared THE measure (definition text); aggregated an explicitly-labeled O(m) variant, not width-monotone (kept Remark); every claim and every experimental number names its engine; abstract claims carry hypotheses | §3, §5; ADR 0003; ledger #2 |
| **M10** machine-checked overstated | Honest restatement everywhere + the gap narrowed: mean-violation identity newly mechanized (complementarity form) with three added integral laws (∫-cong/∫-add/∫-const); zero postulates; degenerate-model caveat disclosed in print | formal/Hardness/MeanViolation.agda; App. repro; ledger #3 |
| **M11** definitional/notational rigor | Eq. (2) componentwise sup + single global β convention; reference measure defined before any Pr (Def. 1); §5 silent redefinition deleted; H eliminated (η; sup D → D̄_j); amsthm loaded, unnumbered proofs; Theorem-1 proof de-tutorialized in App. FS; "nearest of all" corrected; fig:f_z3 caption fixed. Additionally found & fixed in the worked example: Step-2 brittleness formulas used the favorable extremes; Example 2's support was U[30,90] not U[20,110] (now matching the released goldens β = (0,90,1200), η₂ = 1/3) | §3, §5, App.; farmer §6.4 |
| **M12** length and register | All named cuts executed: tutorials (Minkowski, Dirac, abs. continuity, convolution recaps, toy example, duplicate inclusion–exclusion), Block A dropped (10-line calibration remark), Block C → scored Γ-competitor with three statistics, Block D → exploratory remark with partial correlation, duplicate Garajová review cut, Theorem 1 → appendix. Pages 58 → 51 (−12% net) because the referee's mandated additions (head-to-head + misspecification §6.2, three-problems §4.2, interpretability §3.4, ICC §2.2, stratified Block B, iso-cost panel) were reinvested into the freed space; the lecture-note register is gone. Candidate further cuts if the editor requires raw length: legacy microgrid panel → appendix; App. FS → supplementary material; farmer Examples 1–2 merged | §6; M0 cut ledger |

### Minor comments

| Point | Resolution |
|---|---|
| **m1** "pre-registered" ×3 | All 7 occurrences → analysis-plan phrasing; file renamed (ledger #4) |
| **m2** grammar + self-citations | Fixed; self-citations phrased as the authors' prior work |
| **m3** μ_j = 0 boundary + strictness | Prop. 3 restated with μ_j = 0 ⇒ η_j constant; strictness condition E[(D−D̄_j)1{·}] ≠ 0 + remark it holds automatically on the interval family (proofs/03 + §5 + appendix); numerically locked (`check_mu_zero_constancy`) |
| **m4** properties vs infeasible x | Extended: "for every x ≥ 0" (proofs never use feasibility); `check_infeasible_x` locks it numerically (ledger #12) |
| **m5** independence footnote | Promoted to numbered Assumption 1 with a realism discussion; only F_S consumes it — η_w/η_agg need within-row structure only |
| **m6** "material" undefined; reconcile with τ_b = 0.84 | Formal definition (analysis plan; `_stats.material_reversals`); 60% under it; reconciliation: high global concordance and frequent local reversals coexist — stated in §6.2 (ledger #13) |
| **m7** sibling project anonymous | SIROM named and cited in §6.6 (Butkeraites, de Salles Neto & Gendreau 2022, ESWA, doi:10.1016/j.eswa.2022.117337); backend path/commit stamped into every CVRP artifact (`sirom_provenance()`, DOI as default URL); hardcoded path → `SIROM_BACKEND` env. **Closed.** |
| **m8** NVDIC = 0 asserted, not shown | `nvdic.py` emits per-constraint Cheng-eq.-4 components; the frontier panel shows NVDIC becoming positive exactly on nominally violated plans (worked value 0.047 at two-thirds solar) |
| **m9** sugarcane scenario-average model | Both branches: the interval-model computation is now primary (Example 3a, η₃ = 3/4 via the MVI, matching all committed goldens) and the 3-uniform composite is kept as the explicitly-flagged K = 3 illustration (Example 3b) with the model difference stated ("a U[16,24] yield is not the mean of the three sub-uniforms") |
| **m10** Irwin–Hall attribution | Olds 1952, Bradley & Gupta 2002, Sadooghi-Alvandi et al. 2009 cited at both formula sites; Irwin/Hall scoped to the iid case (proofs/06 + §2.4 + §4) |
| **m11** typos/style batch | "We investigate" died with Block D; `\bigtimes` → product notation; Block-A "Mean Gap" died with Block A (the regenerated gap column is documented); RIM unified; p_j = 1/m default now in the definition text |

### Questions for the authors

| Q | Answer in print |
|---|---|
| **Q1** what does η carry beyond (E[Z⁺], β); why is Theorem 1 in the main text? | Nothing beyond the pair — stated as the two-number-sufficiency framing of Lemma 1 (§3). Theorem 1 demoted to a compact statement + appendix, kept as "of independent interest: yields quantiles and P(S ≤ t), which η_agg does not need" (§4.3) |
| **Q2** why trust the validity results if one rejects the uniform measure? | The misspecification study: η scored under the (wrong) uniform measure still attains the highest median τ_b under every alternative oracle tested, degrading ≤ 0.04 (tab:headtohead); plus the η_DR discussion point |
| **Q3** one experiment where η beats every baseline against a non-circular ground truth? | tab:headtohead — η_w leads all baselines in all 7 columns; under the reference measure with CI separation; the magnitude-oracle/η_agg circularity cell is flagged and excluded from claims |
| **Q4** recompute CVRP exact aggregated η; do sampled conclusions survive? | Done: exact O(m) η on every pool, per-instance max|exact − sampling| reported, every τ analysis re-run on the exact value with the sampling column kept and a per-decision `survives_on_sampling_estimator` flag (suite artifact regenerating at ledger time) |
| **Q5** what exactly is mechanized in Agda, against which axioms? | Boundedness + the mean-violation identity (complementarity form), against the `RealsWithIntegral` record (ordered field; sup with monotonicity; ∫ with monotonicity, non-negativity, unit bound, congruence, additivity, unit normalization); zero postulates; ℚ instance for the algebraic layer; no analytic instance, degenerate models admitted — stated verbatim in the reproducibility appendix and `formal/POSTULATES.md` |

## Status

All gates at freeze: `agda --safe` + postulate-grep GREEN; `pytest -q` GREEN (75 tests incl. proof gate, goldens unchanged); `latexmk` GREEN (0 errors / 0 undefined / 0 multiply-defined); `tools/claims_lint.py` GREEN; zero DATA-PASS markers. CVRP closed: exact recompute on all pools (sampled conclusions survive, max|Δ| ≤ 0.022 suite-wide), 9-cell breadth suite regenerated, full-instance tier reported honestly (exact η at m = 1119 in 85 ms; CBC candidate generation exceeded the host budget — the bottleneck is constructing candidates, never evaluating η). Outstanding: none. SIROM is cited by its published DOI (Butkeraites, de Salles Neto & Gendreau 2022) and Epic E8 is mirrored to the Obsidian backlog board (2026-06-10). Epic E8 closed, 19/19 stories done.

---

## R4 addendum (2026-06-11; fourth round = R3-Accept withdrawn → Major revision)

Appended, not rewritten: the R1 history above stands. Closure of the R4 musts/necessaries:

| R4 item | Closure |
|---|---|
| Claim 1 — sign law displayed as −sign(μ_j) (negation of the truth) in Prop. 4 + conclusion + appendix | Corrected to **sign η′_j(s) = sign(μ_j)** at all 3 displays + `proofs/03-monotonicity.md` (2 sites) + both harness docstrings; `check_monotonicity` now exercises the **displayed formula** by central finite differences, not only the semantic direction |
| Claim 2 — trichotomy display "η∈(0,1) ⟺ weakly feasible" (false: farmer corn has P=1, η₂=1/3) | Middle row rewritten as "normalized expected severity regardless of feasibility class" with the corn witness cited in place |
| Claim 10 — supp(Z_j) display missing the x_i multipliers | Restored; component list (l_k, r_k) incl. the negated-RHS term now explicit in the reparametrization |
| Claims 5/15 — revision-history language (11 sites) + defensive register (~16 sites) | Rewritten to neutral, self-contained statements |
| Claim 7 — chance baseline sampled while η exact | Chance is now **exact** (closed-form F_S quantile via `OPUUHardness.aggregate_cdf`; Bonferroni per-constraint bound beyond 12 active constraints); `chance_sampled` kept as registered cross-check; H1/H3/H4 re-run under the pre-committed amendment (ANALYSIS_PLAN 2026-06-11); the "buys its lead with scenario sampling" sentence **deleted** and replaced by the axiomatic separation (quantile fails A1/A3) |
| Claim 6 — undeclared target loss; normalized-magnitude oracle missing | "Target functionals, declared before the results" paragraph at the end of §6.1; third oracle E_Q[S]/B printed (tab:headtoheadnorm) with the (uniform × η_agg) cell flagged ‡ as a **full tautology** (τ_b = 1.000, doubling as closed-form-vs-MC validation); honest outcome reported: no unflagged measure exceeds 0.79 there, RRF best (0.78), η_w mid-pack (0.71–0.72), brittleness last |
| Claim 3 — canonicity for the venue | **Theorem `thm:axioms`**: η(P,β) is the unique calibrated (A1), scale-invariant (A2), mixture-affine (A3), severity-proportional (A4) score; axiom-violation table `tab:axioms` (each comparator fails ≥1, each a different one); proof in appendix + `proofs/10-axioms.md` + `check_axioms` numeric gate |
| Claim 13 — full-instance tier "attempted" only | Scored on a seeded **heuristic** route pool (savings + sweep + perturbations, no MILP; seed 20260613): 90/22 candidates, τ_b vs brittleness 0.70/0.69, NVDIC degenerate (demand) / 0.66 (travel), validity 0.70/0.69, full^h row printed |
| Post-re-run claim updates | tab:h1 chance row 0.82 [0.80, 0.85] (exact); §6.2 rewritten from the new artifact: η_w still never beaten in any rate column (margins 0.02–0.04 in 4/6, 0.005 at copula .9, exact tie 0.872 at peaked tn — the tie **persists** under the exact quantile); chance leads raw magnitude 0.957–0.980; composite top-3 claim re-verified (η_w + chance only, worst-column 0.870 vs 0.865); H3 "never loses" **survives** the exact chance (0 losses, all 7 oracles) |

---

## Addendum (2026-12-27; tolerance, H1 rule, microgrid)

Appended, not rewritten: the entries above record what earlier versions claimed. These no longer hold:

| Earlier entry | Now |
|---|---|
| "H1 supported against all six" (tab:h1) | Not supported against any: the plan's second condition fails for all, and the code had ignored it |
| #11, H1: NVDIC the most divergent (0.49) | NVDIC cannot rank nominally feasible candidates; 0.49 was solver residue |
| #7, M6: "zero losses" at top-pick selection | True by construction (every pool has a strongly feasible candidate); not evidence for η |
| M7: microgrid iso-cost frontier as the primary decision case | Its numbers were found by search; now an illustration. Evidence: 48 sites on NASA POWER data |
| M7, R4 Claim 13: NVDIC "rankable" under travel-time uncertainty | Solver residue; NVDIC cannot rank there either |
| M6: η_w vs brittleness 0.912 vs 0.870 | 0.921 [0.913, 0.931] vs 0.873 [0.852, 0.885] (ties at one tolerance, native CBC) |

### Correction, 2026-12-28 (third independent review)

| Entry | Now |
|---|---|
| Row above, "the plan's second condition fails for all" | That was the plan's original rule. The rule in force is revision R1 (exact sign test over grid cells, Holm): redundancy is rejected only against the radius of robust feasibility (8 of 8 cells, p = 0.004), not against brittleness (4 of 8, p = 0.64) |
| #13, "the informal 70 %" on the feasible pools | 66 % (112 of 169) by the plan's definition; the script used smaller margins. The mixed pools stay at 60 % |
| Γ non-ranking on 24 % of pools | In 107 of those 114 pools the cause is our implementation: a row with no active uncertain term gets budget 0 |

### Correction, 2026-12-28 (Γ comparator, made after seeing the results)

| Entry | Now |
|---|---|
| Row above, and the Γ row of the head-to-head | Only rows the uncertainty can violate limit Γ (amendment in `experiments/ANALYSIS_PLAN.md`). Median τ_b with the violation rate goes from 0.632–0.764 to 0.820–0.863; η_w leads by 0.010–0.102 instead of 0.109–0.289; Γ cannot rank 9 pools instead of 114. On the binary cells (and on normalized magnitude) Γ is ahead of η_w |
| CVRP, "the radius cannot rank" | False: the value 0 came from our implementation (tight equality rows without uncertainty). Corrected and rescored from the stored routes: the radius orders 198 of 199 subsampled pools and is the measure closest to η there (median τ_b 0.74–1.00 under demand, 0.87–0.97 under travel time; at or above 0.95 in 5 and 2 of the 9 cells). No radius changes on the grid or the microgrid |

### Correction, 2026-12-29 (origin of the measure)

| Entry | Now |
|---|---|
| Ledger #1, "novelty narrowed to (a) brittleness normalization" | The normalization is not new here: brittleness, the aggregated form, and the endpoint η = 1 come from the doctoral thesis (Butkeraites 2021, §4.2), now cited. New here: per-constraint and weighted forms, closed-form evaluation, the properties, the optimization theory, the Lean proofs, the computational study of the paper |
| "In our own earlier work we applied brittleness- and hardness-type scores" (§3) | False for hardness: the thesis records that it was not applied to the SIROM solutions nor to target localization, because it came later. Rewritten |
