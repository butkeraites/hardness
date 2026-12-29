# R6 Plan — Cut, Sharpen, Reposition (Epic E13)

**For:** Claude Code, picking up after the R5 execution (E9–E12 done: optimization section integrated,
η_DR delivered, eta_opt harness gated).
**Referee verdict being absorbed (R6, on main(3).pdf):** *major revision, borderline positive at
top-0.5%*. No mathematical errors alleged — the round is entirely identity, hierarchy, precision, and
length. The reviewer's instruction is explicit: **"The paper's next revision should not add more. It
should cut, sharpen, and reposition."**

**The one strategic rule for this epic: ADD NOTHING.** No new theorems, no new experiments, no DR
generalizations beyond the density band. Every story below is subtraction, reordering, or rewording.
If you find yourself writing new mathematics, stop and flag it for Renan.

**How to consume:** same conventions as `R5_PLAN.md` — register Epic E13 in `BACKLOG.md` first;
re-anchor every edit by grep (line numbers are from the 3032-line main.tex / 69-page PDF of
2026-06-12 and will drift); run the three CI gates + `pytest -q` + `make_tables.py --check` at every
phase boundary; re-derive any displayed identity you touch (none should need touching this round —
that is itself a check).

**Audited current state (2026-06-12):** 69 pp; flagged phrases present at main.tex:101
("novelty is narrow and lies in the denominator"), sections/optimization_over_hardness.tex:147
("earns its keep"), :187 ("never present this system"); "All propositions are verified numerically"
inside the contributions list (~2218); "convex program" appears 3× in main.tex, 2× in the section;
abstract contains the density-band clause but NOT the residual-dependence sentence, and the
Charnes–Cooper summary in the contributions lacks the slab qualifier.

---

## Phase A — Repositioning (the paper's identity)

**A1 — Rebuild the contribution statement around the convexity theorem.**
Anchor: grep `novelty is narrow` (~main.tex:101). Replace that block with (adapt freely, keep the
content):

> The central mathematical fact of this paper is that brittleness-normalized expected violation has
> convex superlevel sets on the nonnegative orthant, despite being a ratio: the truncated mean and
> its worst-case normalizer vanish together on the strong-feasibility boundary, so the protected and
> exposed branches join convexly (Theorem~\ref{thm:opt-quasiconcave}). This single property turns the
> score into a constraint system: it yields a convex family of robust counterparts RC(τ) indexed by a
> severity-protection level, interpolating continuously from the unprotected problem to Soyster's
> worst-case counterpart, with exact value and separation oracles from the closed forms, dual prices
> at regular optima, and a distributionally robust extension over a likelihood-ratio band.

Then restructure the introduction's contribution list as a visible hierarchy of THREE main results
(reviewer item D): (1) representation/calibration — what hardness is (`thm:axioms` + Lemma `lem:mvi`);
(2) convex superlevel sets — why hardness optimizes (`thm:opt-quasiconcave`); (3) the robust
counterpart and its DR extension — what optimization model it yields (RC(τ) theorem + η_DR theorem).
Everything else (exact CDF, aggregate CDF, monotonicity, maximin, Charnes–Cooper, experiments, Agda)
is explicitly introduced as *supporting* material, one sentence each.
AC: intro names exactly three main theorems; "narrow novelty" framing gone; latexmk green.

**A2 — The "self-normalized ICC" positioning sentence.**
Place in §2 positioning AND in the §opt-hardness opening (reviewer item 2, "essential"):

> Since η_j(x) ≥ τ ⟺ E[Z_j(x)⁺] ≤ (1−τ)·β_j(x), the τ-hardness counterpart is an integrated
> chance constraint whose violation budget is *endogenous*: the admissible expected violation is a
> fixed fraction of the solution's own worst case, rather than an exogenous tolerance ρ. The
> endogeneity is what produces the gluing geometry of Theorem~\ref{thm:opt-quasiconcave} — an
> exogenous-ρ ICC feasible set is convex but cannot recover strong feasibility at any finite ρ,
> while RC(τ) reaches Soyster exactly in the limit τ→1.

AC: sentence (or equivalent) present at both sites; no claim that ICC sets are non-convex (they are
convex — the distinction is endogeneity and the Soyster limit, not convexity).

**A3 — New related-work subsection §2.4.**
Title: "Convex risk constraints, fractional programming, and distributionally robust counterparts."
Content (one paragraph each; this is positioning, not survey): (a) ICC feasible sets are convex
(Klein Haneveld & van der Vlerk 2006) and chance-constraint convexity has its own classical theory
(Prékopa); position RC(τ) as the self-normalized member per A2. (b) CVaR and convex risk measures
(Rockafellar–Uryasev 2000 — already in the bib; optionally Artzner et al. 1999 or Föllmer–Schied for
the risk-measure frame); η_DR's density band is the likelihood-ratio/φ-divergence ambiguity family
(Ben-Tal, den Hertog, De Waegenaere, Melenberg, Rennen 2013; Bayraksan & Love 2015; the general
DRO frame Wiesemann, Kuhn & Sim 2014). (c) Fractional programming: Charnes–Cooper 1962,
Schaible 1974, Dinkelbach 1967 (already in bib), sum-of-ratios hardness (Freund & Jarre 2001,
Schaible & Shi 2003, already in bib); quasi-concave programming background (Avriel, Diewert,
Schaible & Zang 1988/2010). (d) Robust-counterpart interpolation: Bertsimas–Sim's Γ (already cited)
and the GRC of Ben-Tal–Boyd–Nemirovski 2006 (already cited) as the existing interpolation devices;
RC(τ) differs by interpolating in severity with a convex, distribution-aware boundary. Renumber
current complexity → §2.5, positioning → §2.6.
New bibtex to append (VERIFY pages/volumes via web before committing — do not trust these from
memory):
```bibtex
@book{BenTalElGhaouiNemirovski2009, author={Ben-Tal, Aharon and El Ghaoui, Laurent and Nemirovski, Arkadi},
  title={Robust Optimization}, publisher={Princeton University Press}, year={2009}}
@article{BenTal2013phi, author={Ben-Tal, Aharon and den Hertog, Dick and De Waegenaere, Anja and
  Melenberg, Bertrand and Rennen, Gijs}, title={Robust solutions of optimization problems affected
  by uncertain probabilities}, journal={Management Science}, volume={59}, number={2},
  pages={341--357}, year={2013}}
@article{BayraksanLove2015, author={Bayraksan, G{\"u}zin and Love, David K.},
  title={Data-driven stochastic programming using phi-divergences},
  journal={INFORMS TutORials in Operations Research}, pages={1--19}, year={2015}}
@article{WiesemannKuhnSim2014, author={Wiesemann, Wolfram and Kuhn, Daniel and Sim, Melvyn},
  title={Distributionally robust convex optimization}, journal={Operations Research},
  volume={62}, number={6}, pages={1358--1376}, year={2014}}
@book{Prekopa1995, author={Pr{\'e}kopa, Andr{\'a}s}, title={Stochastic Programming},
  publisher={Kluwer}, year={1995}}
@book{AvrielDiewertSchaibleZang2010, author={Avriel, Mordecai and Diewert, Walter E. and
  Schaible, Siegfried and Zang, Israel}, title={Generalized Concavity},
  publisher={SIAM}, series={Classics in Applied Mathematics}, year={2010}}
```
AC: §2.4 exists; every concept used in §opt has a §2 home; bib verified; no orphan cites.

**A4 — Abstract rewrite (≤180 words, four claims).**
Claims: (1) definition + self-normalized-ICC relation; (2) exact evaluation with attributed
complexity; (3) the optimization theory — convex superlevel sets, RC(τ) interpolating
nominal→Soyster, *single-ratio maximization convex after Charnes–Cooper on the exposed
positive-denominator slab* (reviewer item 6's exact qualifier); (4) empirical complementarity. Add
the DR limitation sentence verbatim (reviewer item 5):

> This does not remove the reference-measure commitment; it robustifies it within a
> likelihood-ratio band.

Remove from the abstract: Agda, CI/reproducibility mechanics, top-pick, case-study specifics.
AC: ≤180 words; both required qualifiers present; grep `Charnes` in contributions also carries the
slab qualifier.

---

## Phase B — Theorem hierarchy and precision

**B1 — Make the superlevel theorem the visible centerpiece.**
Anchor: `thm:opt-quasiconcave`. Restructure its proof into the reviewer's six labeled steps
(most content exists; this is re-organization): Step 1 objects (φ_j, ĝ_j = ess sup); Step 2
convex/affine; Step 3 branch split; Step 4 exposed branch ⟺ convex sublevel; Step 5 mixed segments
via the crossing point; Step 6 — NEW formal remark, "why the gluing needs the denominator":

> Remark (the normalization creates the gluing). For an exogenous-normalizer score
> 1 − φ_j(x)/ρ with fixed ρ > 0, the superlevel sets are convex but never recover
> {ĝ_j ≤ 0}: the score is below 1 wherever φ_j > 0 and equal to 1 on a set that ρ does not
> control. For a normalizer not vanishing on the strong-feasibility boundary (e.g. dividing by a
> positive affine h(x) with h > 0 on {ĝ_j = 0}), the analogue of S_j(τ) is the union
> {ĝ_j ≤ 0} ∪ {φ_j ≤ (1−τ)h}, and the mixed-segment argument fails: at the crossing point
> ĝ_j = 0 one has φ_j = 0 but (1−τ)h > 0, so the exposed-branch inequality is strict there and
> nothing forces it to hold just inside the exposed region along the segment — convexity of the
> union is no longer guaranteed. It is the simultaneous vanishing φ_j = β_j = 0 on {ĝ_j = 0}
> that joins the branches.

CAUTION before committing this remark: re-derive it (the process rule). The exogenous-h case needs
either a genuine 2-D counterexample (construct one numerically with the harness — add it as an
assertion block T8 in `experiments/eta_opt.py` only if a counterexample is found; if the union
happens to remain convex for affine h, weaken the remark to "the proof breaks" rather than "the set
is nonconvex") — do NOT assert nonconvexity without a witness.
AC: six-step proof; Step-6 remark with either a numerical witness or the weakened phrasing;
re-derivation recorded in `proofs/10-optimization.md`.

**B2 — "Exact-oracle convex program" sweep + separation spec.**
Grep `convex program` (5 sites). Where RC(τ) or the CC-transformed problem is described, use
"exact-oracle convex program" / "convex optimization with closed-form value and separation oracles";
never let it read as a conic/tractable-reformulation claim. At the separation discussion
(Theorem RC, item (iii) area), insert the three-case oracle spec verbatim (reviewer item A):

> For a candidate x̄ the oracle returns: (a) if ĝ_j(x̄) ≤ 0, "feasible for j"; (b) if
> ĝ_j(x̄) > 0 and φ_j(x̄) ≤ (1−τ_j)ĝ_j(x̄), "feasible for j"; (c) otherwise the globally valid
> affine cut with coefficients (∇φ_j(x̄) − (1−τ_j)ā_j, E[b_j 1{Z_j(x̄)>0}] − (1−τ_j)b̲_j).
> Each call costs Θ(2^{K_j}) under the closed-form engine; the iteration complexity of the outer
> cutting-plane scheme is standard and not analyzed here.

(Re-derive the constant term of the cut before committing — write the cut as
E[w* Z_j(x)] ≤ (1−τ_j)ĝ_j(x) expanded in x, and check it equals the (c) coefficients.)
AC: all 5 sites qualified; oracle spec present; cut coefficients re-derived in the proofs note.

**B3 — Dual-price precision.** Grep `dual variables carry` (section intro, ~line 27) and any other
unconditional dual-price prose. Rewrite to "at regular optima (Slater + active-constraint
differentiability, as stated in Theorem~…), the multipliers admit the interpretation…".
AC: no unconditional dual-price claims.

**B4 — Demote numerical verification from the contributions.** Anchor ~2218 ("All propositions are
verified numerically…"). Remove from the contribution list; keep one sentence in §reproducibility.
Keep the Agda sentence there too (it is already scoped); it should not appear in the abstract (A4).
AC: contributions list contains mathematics only.

**B5 — Register sweep (meta-commentary).** Targets (grep each): "earns its keep" (section:147 —
replace with the reviewer's own formal sentence: "Thus the normalization is essential: both φ_j and
β_j vanish on the strong-feasibility boundary, making the protected and exposed branches join
convexly", then let the B1 Step-6 remark carry the substance); "never present this system as
describing the full S_j" (section:187 — rewrite as a formal scope statement: "the semi-infinite
system describes S_j(τ_j) ∩ {ĝ_j ≥ 0}; the full superlevel set is its union with the Soyster
halfspace"); "the tension is named and managed" (grep; neutralize); any survivor of
`plainly|honest|not hidden|not a slogan|deliberately`. AC: grep list clean (≤2 legitimate uses).

---

## Phase C — Cut to ≤45 pages

Page budget (targets, not laws — record actuals in the story close-out):
intro 3 · related 4.5 · measure 3.5 · closed form 6 · properties 5 · optimization 9.5 ·
computational study 7 · discussion+conclusion 2.5 → ~41 pp main text + appendices.

**C1 — §closed-form compression.** The K=2 worked example, the two PDF-shape figures, and the
geometric-interpretation figure: keep ONE figure in the main text, move the rest + the
implementation notes to an appendix. AC: §4 ≤ 6 pp.

**C2 — Experiments per the reviewer's keep-list.** Keep in main text: non-redundancy/divergence
table; one target-functional (head-to-head) table pair; microgrid (with the RC(τ) optimization
epilogue from R5-S14); CVRP as one compact subsection ("scalable scoring evidence"). Move/compress:
farmer details (≤1.5 pp in main; rest appendix — audit, R5-S30 may have done part), top-pick
(appendix, one in-text sentence — audit R5-S04), artifact/reproducibility discussion (appendix),
runtime exploratory remark (≤2 sentences). AC: computational study ≤ 7 pp; `make_tables --check`
still green after any table relocation (table files don't move, only their `\input` sites).

**C3 — Final length check.** `pdfinfo main.pdf` ≤ 45 pages before appendices is the goal; if > 45,
the next cuts in priority order: aggregate-CDF theorem statement compressed to a pointer (full
statement already in appendix), §2 history paragraphs (Soyster/Kouvelis exposition), microgrid
legacy panel to appendix. AC: page count recorded; if > 45, deviations justified in the close-out.

---

## Phase D — Gates and close-out

**D1 — Grep gates extended** (in the repro/test gate added in R5-S40): forbid
`lies in the denominator|earns its keep|never present this|named and managed` in tex; require the
abstract to contain "likelihood-ratio band". AC: gates green.

**D2 — Full close-out.** Three CI gates + pytest + make_tables --check; fresh-checkout build;
re-read the new abstract against every section it summarizes (each abstract claim must have a
theorem/table behind it); update `REFEREE_REPORT_R4_ADJUDICATION.md`-style checklist as
`R6_CLOSEOUT.md` ticking each reviewer item 1–8 and A–D with the commit that resolved it.
AC: close-out file committed.

**D3 — BACKLOG/Obsidian.** Register E13 stories + reconcile or flag the Obsidian board.

---

## Do-NOT list (scope guard)
- No new theorems, no new ambiguity sets, no new experiments (the only permitted new computation is
  the B1 Step-6 counterexample witness T8, and only if needed).
- Do not touch `hardness_fechado.py` / `hardness_com_sampling.py` / the service.
- Do not re-run the H1/H4/CVRP campaigns; text edits must not require new numbers. If an edit would
  change a quoted number, the edit is wrong — stop.
- Do not weaken any honesty statement (oracle families, degeneracy reporting, DR residual
  dependence); reposition them as formal scope statements, never delete them.

## Why this round matters (context for the implementer)
The R6 report raised no mathematical errors. (Later correction: the Lean formalization did find
errors in the statements reviewed here; the paper now corrects them.) What the report asked for was
editorial discipline. The reviewer handed us the paper's thesis sentence (A1) and the two precision
qualifiers that prevent the two most likely attack lines (B2's oracle framing, A4's slab + DR
qualifiers). Execute subtraction faithfully: the previous rounds earned the content; this round
earns the form.
