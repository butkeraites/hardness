> Self-generated adversarial review, written to stress-test this
> manuscript before submission. This is not correspondence from any
> journal, editor, or named referee.

> **Note, 2026-12-29.** This report is about a June 2026 version of the manuscript and is kept as history. The three names below are from that
> version; the paper has a single author, Renan Butkeraites. The normalization by
> the worst case is not new in this paper: it comes from the doctoral thesis (Butkeraites 2021, §4.2), which the
> paper now cites.

# Referee Report

**Manuscript:** *Hardness in LP: Formulation, Properties, and Implications for Robust Optimization*
(Butkeraites, Salles Neto, Lodwick)

**Venue tier assumed:** top general optimization journal (Mathematical Programming / Operations Research class)

**Recommendation: Reject in current form, with encouragement to resubmit after major rework.**
The central object is sensible and the reproducibility apparatus is unusually good, but the manuscript
(i) oversells what the measure is, (ii) misses the closest body of prior work, (iii) contains an internal
contradiction between its own theory and its own empirical tables, (iv) builds its computational narrative
on a complexity claim that its own Lemma 1 refutes, and (v) validates the measure against a ground truth
that is essentially the measure itself. Each of these is fixable, but together they require a rewrite of the
framing, the related-work section, and the computational study — not editing at the margins.

---

## Summary of the submission

The paper proposes *hardness* η(x) ∈ [0,1], a per-solution robustness score for LPs under interval
uncertainty: for each constraint, the worst-case violation (*brittleness* β_j) is computed, the violation
Z_j is given a probability law (independent uniforms on the intervals), and
η_j = (1/β_j)∫₀^{β_j} F_{Z_j}(t)dt; constraint scores are combined either by weights p_j ("weighted") or
through the aggregate S = Σ_j Z_j⁺ ("aggregated"). A closed form for F_{Z_j} (generalized Irwin–Hall) and
for F_S (Theorem 1) is derived. Five properties are stated (boundedness, recovery of weak/strong
feasibility, width-monotonicity for the weighted form, positive-scale invariance, continuity), with proofs
in an appendix and a claimed machine-checked companion formalization. A computational study reports a
divergence experiment (Kendall τ_b against six baselines, headline: non-redundancy with NVDIC), grid
experiments, a runtime-correlation block, and two case studies (microgrid sizing, subsampled CVRP
benchmarks).

---

## Major comments

### 1. The paper's own Lemma 1 contradicts its headline framing

The abstract and introduction repeatedly claim hardness "integrates the *entire distribution* of the
constraint violation … not merely its worst case." But Lemma 1 (mean-violation identity) shows

  η_j = 1 − E[Z_j⁺]/β_j.

The measure depends on the violation law through exactly **two numbers**: the first truncated moment
E[Z_j⁺] and the worst case β_j. Two violation distributions with the same E[Z⁺] and the same β are
indistinguishable to η, no matter how different their shapes, tails, or quantiles. "Integrates the entire
distribution" is therefore not a property of η as a functional; it is a description of one way of writing a
mean. The honest statement is: *hardness is the expected positive violation, normalized by the worst-case
violation, under a uniform reference measure.* That is still a defensible and interpretable object — the
normalization is what buys [0,1] boundedness, scale invariance, and the recovery of the weak/strong
classes, and those are genuine contributions — but the manuscript must be reframed around what η actually
is. As written, the framing invites exactly the redundancy critique the paper tries to preempt (see §2
below), and a careful reader reaches Lemma 1 on p. ~25 and feels misled by the abstract.

### 2. The closest prior work is absent: integrated chance constraints and expected-violation measures

Once η is recognized as 1 − E[Z⁺]/β, its nearest relatives are not NVDIC or bw-robustness but:

- **Integrated chance constraints** (W.K. Klein Haneveld, 1986; Klein Haneveld & van der Vlerk,
  *Comput. Manag. Sci.* 2006), which constrain precisely E[Z⁺] — the same functional, unnormalized. The
  ICC literature also develops the CVaR/second-order-stochastic-dominance connections of ∫F.
- **Globalized robust counterparts** (Ben-Tal, Boyd, Nemirovski 2006) and **light robustness**
  (Fischetti & Monaci 2009), which score solutions by controlled violation magnitude outside/inside the
  uncertainty set.
- The general family of expected-violation / soft-feasibility measures in simulation and stochastic
  programming.

None of these are cited. The claimed novelty ("the first measure to integrate the violation distribution")
cannot stand without an explicit comparison to ICC, which integrates the same distribution to the same
first moment. The defensible novelty claims are narrower and should be stated as such: (a) the
brittleness normalization and the resulting [0,1] calibration with η = 1 ⇔ strong feasibility; (b) the
exact piecewise-polynomial evaluation for the interval-LP family; (c) the property suite including the
signed width-monotonicity law. The positioning section must be rebuilt around this. (NVDIC — Cheng et al.,
*Computers & Structures* 2017 — is a reasonable *additional* comparator from the structural-optimization
literature, but it is not the "closest threat"; ICC is.)

### 3. The probabilistic commitment undercuts the interval-uncertainty motivation, and the "ground truth" is circular

The introduction motivates the interval model because robust optimization works "without committing to a
probability distribution on the parameters." Section 4 then commits to a specific joint distribution —
independent uniforms — and every number downstream depends on it. This tension is never confronted. Worse,
the empirical validation inherits it: the Monte-Carlo "ground truth" (realized violation rate and mean
violation magnitude) is computed by sampling **the same uniform measure** that η integrates. The
aggregated η is a deterministic monotone transform of E[S]/B; the ground-truth "mean violation magnitude"
is an MC estimate of E[S]. The reported τ_b = 0.91 between η and the ground truth is therefore close to
tautological, and the comparison is structurally rigged against the distribution-free baselines (β, RRF,
the feasibility label), which by design do not use the measure being sampled. To make the validity claims
meaningful the authors should (i) acknowledge the reference-measure dependence as a modeling choice,
(ii) evaluate all measures against ground truths generated under *misspecified* evaluation distributions
(truncated normals, correlated coefficients, adversarial-mixture draws) and report how fast η's advantage
degrades, and (iii) consider a brief distributionally robust variant (inf over a band of measures) at
least as a discussion point.

### 4. The complexity narrative is wrong by the paper's own lemma

Theorem 1's closed form for F_S costs an inclusion–exclusion over subsets of constraints × per-constraint
power sets — exponential in m — and the CVRP section justifies falling back to sampling because "the
aggregated closed form (cost 2^m over m ≈ 100 constraints) is intractable." But the aggregated hardness
does not need F_S at all: by Lemma 1 and **linearity of expectation**,

  η_agg = 1 − E[S]/B = 1 − (Σ_j E[Z_j⁺]) / (Σ_j β_j),

which requires only the m per-constraint truncated means — no convolution, no subset enumeration, no
independence across constraints (linearity holds regardless). In the CVRP regimes each constraint carries
a *single* uncertain term (K_j = 1), so each E[Z_j⁺] is an elementary one-line integral and the exact
aggregated η at m ≈ 100 costs O(m). The sampling fallback, and the variable cap discussed for the exact
engine, are justified only for the per-constraint problem when K_j is large (evaluating F_{Z_j} is a
hypercube-slice volume, #P-hard in general — Dyer & Frieze 1988 — which the paper should say explicitly
instead of gesturing at exponential term counts). The paper must cleanly separate three problems:
computing η_weighted (needs per-constraint E[Z_j⁺]; exponential/#P-hard in K_j), computing η_agg (sum of
the same quantities; *linear* in m), and computing the full CDF F_S (Theorem 1; exponential in m, and of
independent interest only). As it stands, a central theorem is sold as necessary for a computation it is
not needed for, and an experiment's methodology (sampling on CVRP) is justified by a non-existent
obstruction. Section 4's title promises "computation and complexity"; no complexity statement is ever
formalized.

### 5. Internal contradiction: the Block-B text claims the opposite of the Block-B table

§6.4 states "Hardness decreases monotonically as δ grows," and the caption of the corresponding figure
repeats it. Table (blockB-summary) shows the opposite in most cells: mean η **increases** with δ — e.g.
sparsity 0.50/general: 0.297 → 0.302 → 0.311 → 0.322 across δ = 0.05…0.30; sparsity 0.30/general:
0.673 → 0.718 → 0.744 (→ 0.713). Ironically, the increase is *consistent with the paper's own
Proposition 3*: for nominally infeasible constraints, widening the intervals raises η_j. This strongly
suggests the candidate pools contain nominally infeasible solutions, the narrative was written from the
expected story rather than the data, and nobody reconciled the two. This must be fixed: either the data
are wrong, or the text and figure caption are, and the resolution should be reported explicitly (it would
in fact be a nice empirical confirmation of the signed monotonicity law, if that is what is happening).

### 6. The headline experiment establishes divergence, not superiority — the decisive comparison is missing

Low τ_b against each baseline shows η orders solutions *differently*; it does not show η orders them
*better*. The only way to close that argument is a head-to-head table: τ_b(measure, ground truth) for
**every** measure, including all six baselines, side by side with η — under the original uniform
evaluation measure *and* under the misspecified ones of point 3. The text asserts in the limitations that
hardness "is never worse than any baseline at selecting a single robust solution," but no table in the
paper supports this. Without it, the reader cannot exclude that worst-case brittleness (τ_b = 0.84
agreement with η) tracks the ground truth essentially as well at a fraction of the conceptual cost.
Additional methodological gaps in the same experiment: (i) the "pre-registered" plan appears to be a file
in the authors' own repository — there is no timestamped third-party registration (OSF or similar); call
it an analysis plan, or register it; (ii) the redundancy criterion "median τ_b ≥ 0.95" is arbitrary and
unjustified; (iii) what test statistic is being Holm-corrected? Testing "median τ < 0.95" requires a
specified test (sign test? bootstrap inversion?) — name it; (iv) instances are generated on a grid but the
bootstrap appears to resample instances i.i.d., ignoring the cell structure.

### 7. Both case studies have unaddressed confounds

**Microgrid (§6.7):** the five plans are described as "essentially equal cost" but range 50.5–56.2 (an
11% spread), and — decisively — the realized-robustness ranking coincides *exactly* with the cost
ranking. A baseline of "rank by capital cost" achieves Spearman ρ = 1.00 against the ground truth, equal
to η and with no probability theory at all. The case study as designed cannot distinguish η from "more
spend, more robust." Construct plans on a genuine iso-cost frontier or add cost as an explicit competitor.
**CVRP (§6.8):** route pools are as small as n = 4–6; Kendall τ_b over 4–6 items is so coarse (few
attainable values, huge variance) that medians and CIs over such pools carry little information — report
pool-size-stratified results or enlarge pools. Subsampling every instance to the depot + 8 nearest
customers also weakens the "recognized benchmark" claim; what remains is a 9-node family that shares only
the name with Set A. The scope paragraph is commendably honest that much of the "non-redundancy" against
NVDIC/RRF is those measures being *unrankable* (degenerate) rather than divergent — but then the abstract
should not count them as measures η was shown to diverge from.

### 8. Interpretability of the [0,1] scale is never confronted

The microgrid table contains a plan with η_wgt = 0.655 whose realized shortfall probability is 100%; the
paper's own farmer worked example yields η₃ ≈ 0.76 for a solution violated with probability ≈ 0.76 (I
verified both numbers numerically). A normalized score in [0,1] will inevitably be read as "degree of
protection," yet η can sit at 0.65–0.76 for solutions that are violated almost surely, because η blends
violation *probability* with violation *magnitude relative to the worst case*. This needs a dedicated
discussion: what does η = 0.7 license a decision-maker to conclude? At minimum, recommend reporting η
jointly with P(violation) (which the same machinery yields for free as F_Z(0)), and warn against the
probability reading.

### 9. Which measure is the paper proposing? Weighted vs. aggregated is unresolved

The two engines are different measures with different properties: monotonicity holds for the weighted form
and *fails* for the aggregated form (the authors' own Remark 2 reports ≈40% non-monotone instances);
scale-invariance holds per-constraint for weighted but only uniformly for aggregated; the weighted form
needs weights p_j for which no elicitation guidance is given; experiments switch between engines
(closed-form weighted in some sections, sampled aggregated in others). The abstract states flatly that
hardness "is monotone in the uncertainty width" — an overclaim on two counts (engine and the μ_j ≤ 0
hypothesis). Pick a primary engine, state every abstract-level claim for that engine with its hypotheses,
and demote the other to a variant.

### 10. The "machine-checked proofs" claim overstates the formalization

The abstract: "the proofs are machine-checked in a companion formalization." I inspected the companion
`formal/` library: it mechanizes **one** property (boundedness, `Hardness/Bounded.agda`), and does so
relative to an *abstract record* of real-analysis assumptions (`RealsWithIntegral`) of which no concrete
instance is constructed — i.e., the theorem is conditional on typed hypotheses about ℝ, sup, and ∫ that
are themselves unverified. Recovery, monotonicity, affine invariance, and continuity are not formalized at
all. Either complete the formalization before claiming it, or state precisely: "boundedness is mechanized
in Agda relative to an axiomatized integration interface; the remaining proofs are checked numerically."
The numerical cross-check harness (`check_proofs.py`) is genuinely valuable and can be advertised honestly
as such.

### 11. Definitional and notational rigor below the bar for this venue

- Eq. (2) defines β(x) by a malformed set-builder (β is a function whose *value* is written as a set);
  write β_j(x) = sup{…} componentwise.
- Eq. (3) takes Pr(·) before any probability space exists — §3 is explicitly distribution-free, and the
  measure arrives only in §4. The definition of the paper's central object is incomplete where it is
  given. State the reference measure in the definition.
- β is sup g in §3 but silently redefined as (sup g)⁺ in §5's "Conventions."
- H and η are used interchangeably without H ever being defined (e.g., Prop. 1's proof concludes
  "H ∈ [0,1]"; Lemma 1 concludes with H).
- `\newtheorem{proof}{Proof}` produces *numbered* proof environments and shadows amsthm's proof; amsthm
  is never loaded. Theorem 1's "proof" embeds tutorial digressions (what a Dirac measure is, what
  absolute continuity means, a "toy example") inside the proof environment.
- Table 1's text calls the chance-constraint quantile "the nearest of all" at τ_b = 0.82, but brittleness
  is nearer at τ_b = 0.84.
- Figure `fig:f_z3`'s caption/lead-in says it shows the CDF of S; it plots F_{Z₃}.

### 12. Length and register

The manuscript reads as lecture notes in several stretches: definitions of Minkowski sums, supports, Dirac
measures, convolution, absolute continuity, and catastrophic cancellation are all spelled out; the
inclusion–exclusion intuition is given twice; §6 re-reviews Garajová et al. after §2 already did; Block A
(reproduction of another paper's results, with near-constant outcome columns and an unexplained negative
"gap") adds little and Block C's comparison is a single scatter plot with no statistic attached. Block D
("hardness predicts solver runtime") is asserted as confirmed in §6.6 ("The findings confirm…") while the
limitations correctly downgrade it to exploratory — and it never defines how a *solution-level* score
becomes an *instance-level* predictor, nor controls for the obvious confounders (δ, density, m, n). I
estimate the paper should shrink by ~40%: cut the tutorials, move Block A to an appendix or drop it, make
Block C statistical or drop it, and fold Block D into a short exploratory remark.

---

## Minor comments

1. Abstract: "pre-registered" appears three times; see Major 6(i).
2. §3.2: "A recent studies have already demonstrated" — grammar; also both supporting citations are
   self-citations, which is fine but should not be phrased as independent validation.
3. §5, Prop. 3: the boundary case μ_j = 0 (η constant in s) is silently absorbed by the sign statement;
   say so. Also "sign η′ = −sign(μ)" needs E[(D−H_j)1{·}] ≠ 0 for strictness; as stated, equality cases
   make the displayed sign identity an inequality.
4. §5 properties are stated "for every feasible x," yet §6.7 scores infeasible plans. Either extend the
   statements (they do hold) or restrict the experiments.
5. The independence-across-constraints footnote in Theorem 1 deserves more than a footnote. It rests on
   assuming a_{ji} and a_{ki} are independent across rows — a strong modeling choice when the same
   physical quantity (e.g., a common technology coefficient or yield) appears in several constraints, in
   which case the violations Z_j, Z_k are correlated and Theorem 1 does not apply. Discuss when row-wise
   independence is realistic.
6. §6.2 "On 70% of instances η and worst-case brittleness exhibit a material pairwise reversal" — define
   "material," and reconcile with the high median agreement (τ_b = 0.84).
7. §6.8: "the sibling project" is never named or cited; a top journal will not accept an anonymous
   dependency in the experimental pipeline.
8. Microgrid: NVDIC = 0 for all weakly feasible plans is asserted; show the computation or cite the
   defining equation used, since this degeneracy carries much of the argumentative weight.
9. The farmer §6.7 sugarcane example models the yield as the *average of three scenario uniforms* — a
   different uncertainty model than the interval model used everywhere else (a U[16,24] yield is not the
   mean of U[16,18], U[18,21], U[21,24]). Motivate or change.
10. References: Hall (1927)/Irwin (1927) do not cover heterogeneous ranges; the generalized
    (non-identical uniforms) case goes back at least to Olds (1952) and has modern treatments
    (Bradley & Gupta 2002; Sadooghi-Alvandi et al. 2009). Cite the actual sources of the formula in
    Eq. (cdf_irwinhall).
11. Typos/style: "Having established… We investigate" (capital W mid-sentence, §6.6); `\bigtimes`
    rendering; Table blockA "Mean Gap" negative values unexplained; "RIM" vs "rim" inconsistent;
    `weights p_j` default 1/m appears only inside an algorithm box.

---

## Questions for the authors

1. Given Lemma 1, what decision-relevant information does η carry beyond the pair (E[Z⁺], β) — and if
   none, why is the CDF machinery (Theorem 1) in the main text rather than an appendix?
2. Why should a reader who rejects the uniform-independent reference measure still trust the empirical
   validity results? (Cf. Major 3.)
3. Can you exhibit one experiment in which η's ranking beats *every* baseline against a ground truth that
   is *not* generated from the measure η integrates?
4. For the CVRP study: please recompute the exact aggregated η via Σ_j E[Z_j⁺] (Major 4) and report
   whether the sampling estimator's conclusions survive.
5. What exactly is mechanized in the Agda development at submission time, and against which axioms?

---

*Verification notes (for the editor): the worked farmer example was re-derived numerically (η₃ ≈ 0.763,
matching the paper's ≈ 0.76; the same solution has violation probability ≈ 0.76, cited in Major 8). The
Block-B table values quoted in Major 5 are transcribed from the manuscript's Table `tab:blockB-summary`.
The cited prior work (Cheng et al. 2017 / NVDIC; Klein Haneveld 1986 ICC; Garajová–Hladík–Rada 2025) was
confirmed to exist as described.*
