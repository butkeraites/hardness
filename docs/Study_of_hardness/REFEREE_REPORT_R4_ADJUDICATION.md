> Self-generated adversarial review, written to stress-test this
> manuscript before submission. This is not correspondence from any
> journal, editor, or named referee.

# R4 — Adjudication of the Third-Party Review, and Correction of My Own Verdict

**Standing recommendation: my R3 "Accept" is withdrawn. Major revision.**

The third-party review lands several real hits, including two that are flatly mathematical and that I
failed to catch in three rounds. I have verified every one of its sixteen claims against the current
manuscript, the proofs harness, and the baseline code. Below: what is confirmed (with line numbers and
derivations), what is overstated, what is a venue-calibration judgment — and an account of why my
process missed what it missed.

---

## Part I — Claim-by-claim verification

### Claim 1 — Sign law in Proposition 4. **CONFIRMED. Mathematical error in a named result.**

The manuscript displays (lines 1112, 2343, and the conclusion at 2226):

  sign η′_j(s) = − sign(μ_j)  whenever E_j(s) ≠ 0,

alongside the derivative η′_j(s) = − μ_j E_j(s) / β_j(s)² with E_j(s) ≤ 0. Re-deriving: with
φ(s) = E[(μ+sD)⁺], β(s) = μ + sD̄, the numerator identity φ′β − φD̄ = μ·E[(D−D̄)1] is correct, so
η′ = −μE/β². For μ < 0 and E < 0: μE > 0, hence η′ < 0 — η **decreasing**, as the prose and abstract
say. But −sign(μ) = +1 there. **The correct symbolic law is sign η′_j(s) = sign(μ_j)·sign(−E_j) =
sign(μ_j)** (for E_j < 0); the displayed law is its negation. The verbal statements (abstract line ~11,
intro line 118: "widening lowers η_j on nominally feasible constraints and raises it on nominally
infeasible ones") are correct; the three displayed formulas contradict them and the displayed
derivative.

Why every safeguard failed: `check_proofs.py::check_monotonicity` asserts the *semantic* direction
(μ ≤ 0 ⇒ η non-increasing — the true law, which passes) while its own docstring repeats the wrong
symbolic form. The formula was never executable, so the "every property has an executable check" gate
could not catch it. The error is present verbatim in v1, v2, and v3. I reviewed the surrounding proof
in R1, verified E_j ≤ 0, flagged only the E_j = 0 edge case as "minor," and did not propagate the sign
through the final line. That is on me.

**Fix:** replace the displayed law by sign η′_j(s) = sign(μ_j) at 1112, 2226, 2343 (and the
`check_proofs.py` docstring), or display it as "η′_j(s) and μ_j share their sign." One-line fix;
mandatory everywhere.

### Claim 2 — η ∈ (0,1) does not mean weak feasibility. **CONFIRMED (with one nuance).**

Line 1214 displays "h ∈ (0,1): x weakly feasible, with partial violations." The paper's own farmer
example refutes it: the corn constraint is violated under *every* realization (P = 1, η₂ = 1/3), so
the solution is feasible in no scenario — not weakly feasible — yet η(x) = 25/36 ∈ (0,1). The nuance
the meta-review under-credits: **Proposition 3 itself is correct** (it claims only η = 1 ⟺ strong
feasibility, and η > 0); the false statement lives in the unnumbered "Relation to feasibility classes"
display, a v1 leftover that now contradicts the paper's own §3.5 ("η is a severity score, not a
protection probability"). **Fix:** rewrite the middle row as the meta-review suggests — η recovers
strong feasibility at the endpoint and grades normalized expected severity below it, without
classifying weak vs. universally-violated. Mandatory.

### Claim 10 — Support formula missing the x_i. **CONFIRMED. Formula error.**

Lines 647–648 display supp(Z_j) = [Σᵢ a̲_ji − b̄_j, Σᵢ ā_ji − b̲_j]. From Z_j = Σᵢ a_ji x_i − b_j with
x ≥ 0 the support is [Σᵢ a̲_ji **x_i** − b̄_j, Σᵢ ā_ji **x_i** − b̲_j]. The Minkowski-sum line above it
has the same omission, and the reparametrization never states that the k-th range is r_k = (ā−a̲)x_i
for coefficient terms and that the RHS enters as −b_j ∼ U[−b̄, −b̲]. The *implementation*
(`hardness_fechado.py`) does all of this correctly — the error is confined to the manuscript's
display, which is why no numerical gate caught it. **Fix:** restore the x_i factors; define the
component list (l_k, r_k) explicitly including the negated-RHS term; audit τ_J, L_j, R_j notation
downstream. Mandatory.

### Claim 5 — Revision-history language. **CONFIRMED.**

Twelve-plus instances in the current tex (lines 1339, 1483, 1488, 1554–55, 1652, 1694, 1882, 1890,
1960, 2013–14): "the submitted version," "the revised analysis," "the revision instead," a table
caption reading "the submitted version's five plans." This is response-letter material embedded in the
article. I must own this one specifically: in R2/R3 I *praised* these passages as transparency. They
are transparent — in the wrong document. A journal manuscript must stand alone; the diff narrative
belongs in the cover letter. **Fix:** mechanical rewrite to neutral statements (the meta-review's
before/after examples are exactly right). Mandatory.

### Claim 7 — Chance baseline not implemented at full strength. **CONFIRMED.**

`baselines/chance.py` computes the (1−ε)-quantile of the aggregate S by `np.quantile` over sampled
scenarios. On the grid experiments (m = 4) the exact F_S is available — by the paper's own Theorem 1 —
so an exact quantile (piecewise-polynomial inversion) was computable, and per-constraint quantiles are
exactly invertible at any scale. The §6.2 sentence "the chance quantile buys its magnitude-family lead
with scenario sampling, where η_w is evaluated exactly" — a sentence I accepted in R3 — is therefore
unfair as stated: the asymmetry is an implementation choice, not an intrinsic advantage of η. **Fix:**
implement the exact chance quantile where F_S is tractable (the grid), per-constraint exact quantiles
elsewhere, and either drop the sentence or re-establish it against the strongest implementation.
Necessary.

### Claim 6 — Declare the target loss before the experiments. **CONFIRMED as a gap.**

This sharpens my R2-II.C beyond where I took it: I required both oracle families to be printed (done in
v3); the meta-review correctly observes that printing both without *declaring which loss the decision
maker is assumed to care about* leaves the study decision-theoretically unanchored — and that the
natural oracle for a normalized-severity measure (E[Z⁺]/β under the evaluation measure) is missing
from the panel, while its raw-magnitude cousin is the one η loses. The circularity caveat for the
normalized oracle under the reference measure is real but manageable (it is exactly why misspecified
evaluation measures exist in the design). **Fix:** a short "target functional" paragraph before §6.2
naming the candidate losses (rate, raw magnitude, normalized magnitude, worst case, the (η, P) pair),
plus a normalized-magnitude oracle column under the misspecified measures. Necessary.

### Claim 11 — Continuity proof leans on a formula that degenerates. **CONFIRMED (proof-quality, not truth).**

The A.6 argument routes joint continuity through the inclusion–exclusion CDF with normalizer
R_j = ∏ r_jk, which is singular as any r_jk → 0, while the paper elsewhere discusses removing
degenerate ranges. The proposition is true; the proof as written does not cover the boundary it
gestures at. The coupling argument (Z_j(θ) → Z_j(θ₀) a.s. via the shared V_k representation, uniform
boundedness, L¹ convergence of Z⁺, then the ratio analysis) is two paragraphs and airtight. **Fix:**
replace the proof. Necessary.

### Claim 4 — Abstract. **PARTIALLY CONFIRMED.**

Confirmed: the abstract is overcrowded (it inventories the paper, including CI gates), and "continuity
in the data" is stated without the degenerate-corner qualification that Prop. 6 itself carries. The
sign-law sentence in the abstract is verbal and *correct* — it survives Claim 1. The p_j = 0 caveat is
technically right but mostly moot: the paper declares uniform weights as "the hardness measure of this
paper," and Prop. 3 in the body carries the positively-weighted qualifier; the abstract should simply
say "with positive weights" once. The three-claim abstract structure the meta-review proposes is the
right surgery. Necessary.

### Claim 15 — Defensive register. **CONFIRMED.**

Eight instances of "plainly/honest/not hidden/not a slogan" in the tex. Same root cause as Claim 5,
same fix, and again: I rewarded this tone in R2/R3 rather than flagging it. Necessary.

### Claim 16 — Formatting. **CONFIRMED.** `\usepackage{hyperref}` with no `hidelinks`/`colorlinks`
(line 7) — red link boxes in the PDF; dense small tables. Cosmetic; trivial fix.

### Claim 3 — Novelty too narrow for the venue. **JUDGMENT CALL — and the point on which my verdict moves.**

No error here to verify; this is venue calibration. My R1 demanded the honest narrowing; the authors
delivered it; in R3 I treated "narrow but true, unusually well-verified" as sufficient. The
meta-review's position — that a top-0.5% venue requires the normalization to be *canonical*, not just
useful (an axiomatic characterization, a decision-theoretic derivation, an optimization-of-η theory,
or η_DR as a theorem rather than future work) — is the stricter and, I now think, the correct reading
of that bar. Notably, Lemma 1 makes η_DR genuinely cheap to develop (robustifying one truncated mean
over a moment band is standard DRO machinery), so the strongest of these is within reach. Without one
such result, the honest assessment is: strong methodology paper at a very good OR journal; incremental
at the very top. Necessary for the claimed venue.

### Claim 8 (weighted/aggregated comparison table) — **REASONABLE**; the engines are consistently
labeled in v3, but a §3 summary table costs nothing and removes reader state. Recommended.

### Claim 9 (Agda) — **PARTIALLY OVERTAKEN.** The current abstract already says "the complementarity
half of the mean-violation identity" (the meta-review quotes the v2 phrasing). Its residual point
stands: "zero-postulate" is literally true but rhetorically oversells when the analytic layer is
axiomatized as parameters; Appendix C says this precisely, the abstract should not say it at all.
Recommended (move to a one-line mention + appendix).

### Claim 12 (rename "hardness") — **JUDGMENT.** The collision with computational hardness is real
("evaluating hardness is #P-hard" appears, awkwardly, in this very paper) and the proposed subtitle is
sensible; against it, the term has lineage in the authors' prior work. A descriptive subtitle and an
early disambiguating sentence would resolve it without renaming. Recommended.

### Claim 13 (CVRP) — **PARTLY ALREADY IN THE PAPER.** The Scope paragraph already concedes the
unrankability-vs-divergence distinction, the thin travel-time cells, and that the full tier proves
scoring-at-scale only. What is new and right: the framing sentence should be promoted from the Scope
paragraph into the section's opening claim, and one full-size instance with heuristic route pools
would close the "scoring on meaningful candidates" gap. Recommended.

### Claim 14 (promote microgrid, compress farmer) — **AGREED.** Editorial; the farmer section also
contains two of the revision-history instances. Recommended.

---

## Part II — Where the meta-review overstates

Three points, for the record — none changes the verdict. (i) "Fatal conceptual issue": the false
trichotomy is an unnumbered summary display contradicted by the paper's own §3.5 and Prop. 3, both of
which are correct — this is a serious leftover inconsistency, not a defect of the measure or of the
named results. (ii) The p_j = 0 objection is resolved by the declared default in Definition 2; it
costs three words in the abstract. (iii) The Agda criticism partially targets superseded v2 phrasing.
I note these not to soften the verdict but because an author response should know exactly which
ground to concede and which to hold.

---

## Part III — Accountability: why my rounds missed this

A reviewer who signs "Accept" owns what the next reviewer finds. The pattern in what I caught versus
missed is instructive and worth stating plainly. My R1 re-derived Lemma 1 and audited the
*experimental* claims hard; at Proposition 4 I verified E_j ≤ 0, queried the edge case, and accepted
the final displayed sign without propagating the algebra — the one line I did not re-derive is the one
that was wrong. R2 and R3 then audited *change*: artifact–table consistency, oracle symmetry,
statistical honesty. The sign law, the trichotomy display, and the support formula were v1 lines my
reports never touched, so no round ever re-examined them — and the revision-history prose I should
have flagged as register, I credited as candor. The corrective is mechanical and I have applied it
here: every displayed identity gets re-derived from scratch at every round, *especially* the unchanged
ones, and "the harness checks it" counts only when the harness checks the formula as displayed, not
the prose it abbreviates.

---

## Part IV — Revised disposition

**Must fix (before any resubmission):** sign law at 1112/2226/2343 + harness docstring; trichotomy
display at 1214; support display at 647–648 + component definitions; strip revision-history language
(12+ sites listed above); abstract rewrite (three claims, qualifiers on η = 1 and continuity);
`hidelinks`.

**Necessary for the top-tier claim:** one canonicity result (axiomatization, decision-theoretic
derivation, or η_DR as a theorem — the last is the cheapest given Lemma 1); declared target loss +
normalized-magnitude oracle; exact chance-quantile baseline; coupling proof of continuity; defensive
register removed.

**Recommended:** engine comparison table; Agda demoted from abstract; subtitle disambiguating
"hardness"; farmer compressed, microgrid promoted; CVRP claim reframed in its opening; one full-size
scored instance.

**Bottom line.** The publishable core remains exactly what the meta-review says it is — a
brittleness-normalized expected-violation score, exactly computable for interval LPs, complementary to
violation probability and worst-case analysis. The revision machinery built in rounds 1–3 (seeded
artifacts, table gates, honest dual-oracle reporting) is an asset few submissions have. But a wrong
sign in a named proposition, a false feasibility claim in a display, and a wrong support formula are
disqualifying at any serious venue until fixed — and the venue-level bar additionally wants one
theorem that makes the normalization canonical rather than convenient. Major revision.

*Verification notes: sign law re-derived symbolically above and located at main.tex 1112, 2226, 2343;
`check_proofs.py` lines 144–164 inspected (asserts the true direction; docstring carries the wrong
form); trichotomy at 1214 checked against the farmer corn constraint (P = 1, η₂ = 1/3, η(x) = 25/36);
support display at 647–648; revision-history sites grepped (12 hits listed); `baselines/chance.py`
confirmed `np.quantile` over sampled aggregate S; hyperref at line 7 with no link-style options;
current abstract re-read (verbal sign statement correct; "complementarity half" wording present).*
