# Hardness: Execution Backlog (Epics & Stories)

**Companion to `PAPER_PLAN.md`.** This file decomposes the paper plan into an auditable backlog:
epics → stories, each story with explicit, *checkable* acceptance criteria and a named **audit artifact**
(the concrete thing a referee, co-author, or future you can inspect to confirm the work is done and correct).

Authors: Butkeraites, Salles Neto, Lodwick. Created June 2026.

> **Note, 2026-12-29.** The line above is from the planning stage. The paper has a single author, Renan
> Butkeraites. The "co-author" reviews in the stories below describe the plan at that time.

> **Design principle — every claim is backed by an artifact.** No story is "done" on assertion alone.
> Done means a reproducible artifact exists in the repo: a green CI job, a type-checked Agda module, a
> seeded experiment script with committed outputs, a proof a reviewer can follow, or a diff. The
> machine-checked Agda proofs (E3) and the seeded experiment harness (E5/E6) are the two backbones that
> make the whole program audit­able.

---

## How to read this backlog

- **Epic** = a coherent body of work with one owner and one definition of done. Labelled `E0`–`E14`.
- **Story** = a unit of work completable and reviewable on its own. Labelled `E3-S04`, etc.
- Each story carries:
  - **Intent** — one line: what and why.
  - **Acceptance criteria (AC)** — falsifiable, checkable conditions. If you cannot test it, it is not an AC.
  - **Audit artifact** — the inspectable output that proves the AC are met.
  - **Depends on** — upstream stories that must land first.
- **Estimate** uses T-shirt sizes (S ≤ 2 days, M ≤ 1 week, L ≤ 2–3 weeks, XL = research-risk, open-ended).

### Cross-cutting Definition of Done (applies to every story)

1. Work lands on a branch, reviewed by ≥1 co-author, merged via PR (the PR *is* part of the audit trail).
2. Any code path has a test or a script that exercises it; any math claim has a proof or a numeric check.
3. CI is green on the merge commit (typecheck Agda, run pytest, build the paper).
4. Anything random is seeded; seeds and tool versions are committed.
5. The story's audit artifact is linked from the PR description.

---

## Epic map and dependency overview

```
E0  Program governance & audit infrastructure      (enabler for all)
        │
        ├──────────────┬───────────────┬───────────────┐
        ▼              ▼               ▼               ▼
E1 Paper          E2 Axioms &     E4 Baseline     E5 Instance gen
   restructure       proofs           scorers         & ground truth
        ▲              │  ▲                │  ▲            │
        │              ▼  │                ▼  │            ▼
        │           E3 Agda formalization  │           E6 Experiments
        │           (full real analysis) ──┘              H1–H6
        │              │                                    │
        └──────────────┴────────────────────────────────────┘
                                  ▼
                       E7 Reproducibility & release
```

Critical path to a submittable paper: **E0 → E5 → E4 → E6(H1) → E1**.
Critical path to the formal-verification contribution: **E0 → E2 → E3**.
E3 (Agda) and E6 (experiments) run in parallel; both feed E1 (the manuscript) and E7 (release).

| Epic | Title | Owner (TBD) | Primary audit backbone |
|------|-------|-------------|------------------------|
| E0 | Program governance & audit infrastructure | — | CI config, ADR log, repro manifest |
| E1 | Paper restructuring (§1–8 arc) | — | Built PDF + section-mapping table |
| E2 | Formal axioms & mathematical proofs | — | Proof documents, referee-style review |
| E3 | Agda formalization (full real analysis) | — | Type-checked Agda library + CI |
| E4 | Baseline scorers (NVDIC, RRF, chance-ε, bw, β, weak/strong) | — | Unit tests vs. published examples |
| E5 | Instance generator & ground-truth harness | — | Seeded datasets + manifest |
| E6 | Experimental campaign (H1–H6) | — | Seeded scripts + committed results + notebooks |
| E7 | Reproducibility & release | — | One-command repro + archived artifact |

---

## E0 — Program governance & audit infrastructure

**Definition of done:** the repo can prove any result is reproducible and any claim is traceable to an artifact.

### E0-S01 — Stand up CI with three gates
- **Intent:** make "green build" the unit of trust for the whole program.
- **AC:** CI runs on every PR and runs three jobs — (a) `pytest -q` for Python, (b) `agda --safe` typecheck of the `formal/` library (initially a stub module), (c) `lualatex` build of `main.tex`. A red job blocks merge.
- **Audit artifact:** `.github/workflows/ci.yml` (or equivalent) + a passing run linked from the repo.
- **Depends on:** —
- **Estimate:** M

### E0-S02 — Architecture Decision Record (ADR) log
- **Intent:** record every non-obvious choice (Agda reals library, integration model, sampling design) so reviewers see the *why*.
- **AC:** `docs/adr/0001-record-architecture-decisions.md` exists; ADR template in place; the `engineering:architecture` skill format is followed. Each subsequent epic opens at least one ADR.
- **Audit artifact:** `docs/adr/` directory with numbered, dated ADRs.
- **Depends on:** —
- **Estimate:** S

### E0-S03 — Reproducibility manifest & seed registry
- **Intent:** one place that pins versions and seeds.
- **AC:** `REPRODUCE.md` lists Python version, solver (CBC/PuLP) version, `agda`/stdlib versions, and a registry of master seeds per experiment. A `make repro-check` target re-derives one small result and diffs against the committed value (byte- or tolerance-exact).
- **Audit artifact:** `REPRODUCE.md` + `make repro-check` passing in CI.
- **Depends on:** E0-S01
- **Estimate:** M

### E0-S04 — Claim-to-artifact traceability matrix
- **Intent:** every assertion in the paper points to its evidence.
- **AC:** `docs/Study_of_hardness/TRACEABILITY.md` is a table mapping each Proposition/Theorem and each experimental claim (H1–H6) to (i) its proof (E2/E3 module), and (ii) its experiment script + result file. CI fails if a referenced artifact path does not exist (a link-checker script).
- **Audit artifact:** `TRACEABILITY.md` + link-checker job.
- **Depends on:** E0-S01
- **Estimate:** M

---

## E1 — Paper restructuring (§1–8 arc)

**Definition of done:** `main.tex` follows the EJOR/C&OR arc in `PAPER_PLAN.md` §3; every section maps to old block content with nothing silently dropped.

### E1-S01 — Section-mapping table (A–E blocks → §1–8)
- **Intent:** prove the restructure loses no content.
- **AC:** a committed table mapping each old block/subsection to its new home (or to "demoted/cut" with a reason). Matches the italic mapping notes in `PAPER_PLAN.md` §3.
- **Audit artifact:** `docs/Study_of_hardness/SECTION_MAP.md`.
- **Depends on:** E0-S02
- **Estimate:** S

### E1-S02 — Rewrite §1 Introduction + numbered contributions
- **Intent:** lead with the one-sentence claim and an explicit contributions list.
- **AC:** §1 states the contribution (PAPER_PLAN §1), ends with a numbered contributions list and roadmap; survey detail moved to §2. Builds clean.
- **Audit artifact:** PDF diff of §1; PR review sign-off.
- **Depends on:** E1-S01
- **Estimate:** M

### E1-S03 — §2 Background & positioning table
- **Intent:** confront each neighbor (NVDIC, bw-robustness, RRF, weak/strong, chance constraints, Γ-robustness, norm-sensitivity, Irwin–Hall).
- **AC:** §2 contains the comparison table from PAPER_PLAN §2 with all citations verified against `docs/Papers/` and the reference shortlist; no unverified citation remains.
- **Audit artifact:** built §2 + a citation-check note confirming each DOI.
- **Depends on:** E1-S01
- **Estimate:** M

### E1-S04 — §3 The hardness measure (definitions)
- **Intent:** present OPUU framework, brittleness β_j, and η (weighted + aggregated) cleanly.
- **AC:** definitions in §3 are notationally identical to the Agda definitions (E3-S08) and the code (`hardness_fechado.py`); a symbol table reconciles paper ↔ code ↔ Agda.
- **Audit artifact:** §3 PDF + `NOTATION.md` reconciling the three.
- **Depends on:** E1-S01, E3-S08 (notation lock)
- **Estimate:** M

### E1-S05 — §4 Analytical properties as numbered Propositions
- **Intent:** upgrade the Block-C bullet properties into stated theorems with proofs/sketches.
- **AC:** boundedness, feasibility-class recovery, monotonicity in width, affine invariance, continuity each appear as a numbered Proposition with a proof or sketch in-text and full proof in the appendix, each cross-linked to its E2 proof and E3 Agda theorem.
- **Audit artifact:** §4 + appendix proofs + TRACEABILITY rows.
- **Depends on:** E2 (all), E3 theorems (E3-S09…S13)
- **Estimate:** L

### E1-S06 — §5 Closed-form computation & complexity
- **Intent:** generalized Irwin–Hall derivation, weighted/aggregated closed forms, honest complexity, MC estimator.
- **AC:** §5 states the exponential cost in K and m explicitly, includes the catastrophic-cancellation note, and the aggregated-CDF derivation appears in an appendix; claims match `hardness_fechado.py` behavior (E6-S05 runtime curves).
- **Audit artifact:** §5 + appendix derivation + runtime figures.
- **Depends on:** E1-S04, E6-S05
- **Estimate:** L

### E1-S07 — §6 Computational study (lead with H1)
- **Intent:** evidence section ordered by persuasiveness: divergence → correlation → out-of-sample → complexity → case study.
- **AC:** §6 renders figures/tables produced *only* by committed E6 scripts (no hand-made numbers); every figure caption cites its generating script.
- **Audit artifact:** §6 + figure-provenance check (each figure file traces to a script + seed).
- **Depends on:** E6 (H1–H6)
- **Estimate:** L

### E1-S08 — §7 Discussion/limitations + §8 Conclusion
- **AC:** limitations cover uniform/independent assumption, tractability, runtime-prediction demotion; conclusion condenses old Block E.
- **Audit artifact:** §7–8 PDF.
- **Depends on:** E1-S07
- **Estimate:** S

### E1-S09 — Appendices: proofs, aggregated-CDF derivation, reproducibility
- **AC:** appendix bundles full proofs (E2), the aggregated CDF derivation, and a reproducibility appendix pointing to `REPRODUCE.md`, seeds, solver versions, and the service/repo.
- **Audit artifact:** appendix PDF + links resolve under E0-S04 link-checker.
- **Depends on:** E1-S05, E1-S06, E7-S01
- **Estimate:** M

---

## E2 — Formal axioms & mathematical proofs (paper-level)

**Definition of done:** each property in `PAPER_PLAN.md` §4 has a rigorous pen-and-paper proof, reviewed, and stated precisely enough to formalize in E3. **E2 is the human-readable source of truth that E3 mechanizes.**

> Sequencing note: write E2 proofs *before* the matching E3 Agda theorem, but keep them in lockstep — if
> formalization in E3 exposes a gap (a missing hypothesis, a hand-wave), fix the E2 proof and re-review.

### E2-S01 — Precise statement of the model and assumptions
- **Intent:** fix the uncertainty set V (interval box), the violation map g_j, β_j as worst-case violation (a supremum over V), and the weights p_j as a simplex.
- **AC:** a standalone "Model & Assumptions" note states every object with domains and the standing assumptions (independence, uniform priors, bounded intervals); this note is the shared premise for all proofs below.
- **Audit artifact:** `docs/Study_of_hardness/proofs/00-model.md` (or a `.tex` appendix source).
- **Depends on:** E0-S02
- **Estimate:** M

### E2-S02 — Proposition: boundedness η(x) ∈ [0,1]
- **AC:** proof that each per-constraint term lies in [0,1] (normalized by β_j) and the weighted/aggregated forms inherit [0,1]; degenerate β_j = 0 case handled explicitly.
- **Audit artifact:** `proofs/01-boundedness.md` + co-author review.
- **Depends on:** E2-S01
- **Estimate:** M

### E2-S03 — Proposition: recovery of feasibility classes (limits)
- **AC:** proof that η → 1 iff the solution is strongly feasible (no violation anywhere in V) and η → 0 in the fully-infeasible limit; the statement matches the weak/strong dichotomy of interval LP.
- **Audit artifact:** `proofs/02-recovery.md`.
- **Depends on:** E2-S01
- **Estimate:** M

### E2-S04 — Proposition: monotonicity in uncertainty width (V₁ ⊂ V₂ ⇒ η₂ ≤ η₁)
- **AC:** proof that enlarging the interval box does not increase hardness; identify the exact monotonicity (weakly decreasing) and any edge conditions.
- **Audit artifact:** `proofs/03-monotonicity.md`.
- **Depends on:** E2-S01
- **Estimate:** L

### E2-S05 — Proposition: affine invariance
- **AC:** proof of invariance under the stated affine reparameterizations of the constraint data; state precisely which affine maps preserve η and why.
- **Audit artifact:** `proofs/04-affine.md`.
- **Depends on:** E2-S01
- **Estimate:** M

### E2-S06 — Proposition: continuity in the data
- **AC:** proof that η is continuous in (x, interval endpoints) on the region where β_j > 0; characterize behavior at the β_j = 0 boundary.
- **Audit artifact:** `proofs/05-continuity.md`.
- **Depends on:** E2-S01
- **Estimate:** L

### E2-S07 — Lemma: generalized Irwin–Hall CDF via inclusion–exclusion
- **Intent:** the analytic engine — closed-form CDF of a sum of independent non-identical uniforms.
- **AC:** proof of the CDF and of ∫₀^T F via inclusion–exclusion over the power set of components, with the τ_J shifts/signs matching `GeneralizedUniformSum`; correctly attributed as generalized Irwin–Hall.
- **Audit artifact:** `proofs/06-irwin-hall.md`.
- **Depends on:** E2-S01
- **Estimate:** L

### E2-S08 — Theorem: aggregated CDF of S = Σ_j Z_j⁺
- **AC:** proof of the exact CDF of the aggregate via nested inclusion–exclusion over subsets of constraints × power sets of components; integral ∫₀^B F_S with B = Σ β_j derived.
- **Audit artifact:** `proofs/07-aggregated.md`.
- **Depends on:** E2-S07
- **Estimate:** L

### E2-S09 — Theorem: Monte-Carlo estimator consistency
- **AC:** proof that the empirical estimator (E in `hardness_com_sampling.py`) converges to the closed-form η as N→∞, with a rate / concentration statement justifying the bootstrap CIs.
- **Audit artifact:** `proofs/08-mc-consistency.md`.
- **Depends on:** E2-S01, E2-S07
- **Estimate:** L

### E2-S10 — Internal referee pass on all proofs
- **Intent:** adversarial self-review before formalization.
- **AC:** a co-author who did not write a given proof signs off via the `engineering:code-review` style checklist adapted for proofs (assumptions used? gaps? edge cases?); every raised issue is resolved or logged.
- **Audit artifact:** review notes in each `proofs/*.md` + sign-off table.
- **Depends on:** E2-S02…E2-S09
- **Estimate:** M

---

## E3 — Agda formalization (full real analysis)

**Definition of done:** a `--safe` Agda library `formal/` mechanically checks the §4 properties (E2) over a
**real-number foundation with genuine integration** — not postulated analytic facts. The green `agda --safe`
build in CI is the audit artifact for the entire theory.

> **Risk flag (XL, research-grade).** Full real-analysis in a proof assistant is itself a substantial
> undertaking: Riemann/Lebesgue integration, suprema of continuous functions, and continuity arguments must
> exist or be built. Agda's analysis ecosystem is thinner than Lean's `mathlib`. E3-S01 is a real
> go/no-go gate: if no adequate reals+integration foundation is reachable in budget, the ADR must record the
> fallback (e.g., Cubical Agda + a constructive reals development, or importing/porting an existing library)
> before the dependent theorem stories start. Each theorem story is scoped so partial credit is auditable:
> a `Theorem` that type-checks with **zero `postulate`s** in its dependency cone is the bar; any remaining
> `postulate` is tracked in `formal/POSTULATES.md` and counts as not-yet-done.

### E3-S01 — Choose & stand up the reals + integration foundation (go/no-go)
- **Intent:** decide the foundation before building on it.
- **AC:** an ADR evaluates candidates (Cubical Agda + a constructive/Cauchy reals development; `agda-unimath` analysis; a ported Riemann-integration library) against three needs — (i) ordered-field reals with suprema, (ii) a usable definite-integral `∫`, (iii) continuity. A chosen stack compiles a smoke proof under `agda --safe` in CI. The ADR states the fallback if integration proves infeasible.
- **Audit artifact:** `docs/adr/00xx-agda-reals-foundation.md` + green smoke build.
- **Depends on:** E0-S01, E0-S02
- **Estimate:** L (gates all of E3)

### E3-S02 — Reals, ordered field, and suprema layer
- **AC:** the library exposes ℝ with field + order operations and `sup` of a bounded set/continuous function on a box (needed for β_j = worst-case violation). Lemmas: monotonicity of `sup`, `sup` over nested boxes. `--safe`, no `postulate`.
- **Audit artifact:** `formal/Reals/*.agda` type-checks; lemmas have no holes.
- **Depends on:** E3-S01
- **Estimate:** L

### E3-S03 — Definite integral over [0,1] (or the chosen model)
- **AC:** a `∫₀¹ f` (and `∫₀ᵀ f`) with the properties the proofs need: linearity, monotonicity (f ≤ g ⇒ ∫f ≤ ∫g), bounds (0 ≤ f ≤ 1 ⇒ 0 ≤ ∫f ≤ 1), and a fundamental-theorem or change-of-variables lemma sufficient for the β-normalization. `--safe`, no `postulate`.
- **Audit artifact:** `formal/Integral/*.agda` type-checks with the property lemmas proven.
- **Depends on:** E3-S02
- **Estimate:** XL (the hardest single story)

### E3-S04 — Uniform distribution and its CDF
- **AC:** formalize a uniform random variable on [l,r], its CDF F, and the lemmas (monotone, 0→1, continuous) reused later. `--safe`.
- **Audit artifact:** `formal/Prob/Uniform.agda`.
- **Depends on:** E3-S03
- **Estimate:** M

### E3-S05 — Sum-of-uniforms & inclusion–exclusion CDF (mechanize E2-S07)
- **Intent:** the formal counterpart of `GeneralizedUniformSum`.
- **AC:** define the sum of independent non-identical uniforms; prove the closed-form CDF and ∫₀ᵀ F via inclusion–exclusion over the (finite) power set of components. The combinatorial core is fully constructive. `--safe`, no `postulate`.
- **Audit artifact:** `formal/Prob/IrwinHall.agda` + a proof that it agrees with the recursive convolution on small K.
- **Depends on:** E3-S04, E2-S07
- **Estimate:** XL

### E3-S06 — Interval-LP constraint & violation Z_j (mechanize the model)
- **AC:** formalize `LPIntervalConstraint`, the violation `Z_j = a·x − b`, and `build_distribution(x)` as a sum-of-uniforms; β_j as the supremum from E3-S02. Matches the Python semantics and the ≤0 encoding convention.
- **Audit artifact:** `formal/Model/IntervalLP.agda`.
- **Depends on:** E3-S02, E3-S05
- **Estimate:** L

### E3-S07 — Aggregated CDF of S = Σ Z_j⁺ (mechanize E2-S08)
- **AC:** formalize the nested inclusion–exclusion CDF of the aggregate and ∫₀^B F_S. `--safe`, no `postulate`.
- **Audit artifact:** `formal/Model/Aggregated.agda`.
- **Depends on:** E3-S06, E2-S08
- **Estimate:** XL

### E3-S08 — Definition of η(x) in Agda (weighted & aggregated) + notation lock
- **Intent:** the formal definition that §3 (E1-S04) and the code must match.
- **AC:** `η` defined in both modes exactly as the paper; a `NOTATION.md` reconciles paper ↔ code ↔ Agda symbols; reviewers confirm the three are the same object.
- **Audit artifact:** `formal/Hardness.agda` + `NOTATION.md`.
- **Depends on:** E3-S06, E3-S07
- **Estimate:** M

### E3-S09 — Theorem: boundedness η ∈ [0,1] (mechanize E2-S02)
- **AC:** `theorem-bounded : (x : Solution) → (0ℝ ≤ η x) × (η x ≤ 1ℝ)` type-checks `--safe` with no `postulate` in its cone.
- **Audit artifact:** green build; `POSTULATES.md` shows none in cone.
- **Depends on:** E3-S08, E3-S03
- **Estimate:** L

### E3-S10 — Theorem: feasibility-class recovery / limits (mechanize E2-S03)
- **AC:** formal statements of the η→1 (strong) and η→0 (infeasible) limits hold; `--safe`, no `postulate` in cone.
- **Audit artifact:** `formal/Theorems/Recovery.agda` green.
- **Depends on:** E3-S08
- **Estimate:** L

### E3-S11 — Theorem: monotonicity in width (mechanize E2-S04)
- **AC:** `V₁ ⊆ V₂ → η₂ ≤ η₁` proven; relies on `sup`-monotonicity (E3-S02) and integral-monotonicity (E3-S03). `--safe`, no `postulate` in cone.
- **Audit artifact:** `formal/Theorems/Monotone.agda` green.
- **Depends on:** E3-S08, E3-S02, E3-S03
- **Estimate:** L

### E3-S12 — Theorem: affine invariance (mechanize E2-S05)
- **AC:** the affine maps shown in E2-S05 leave η invariant; proven `--safe`, no `postulate` in cone.
- **Audit artifact:** `formal/Theorems/Affine.agda` green.
- **Depends on:** E3-S08
- **Estimate:** M

### E3-S13 — Theorem: continuity in the data (mechanize E2-S06)
- **AC:** continuity of η on the β_j > 0 region formalized and proven; the boundary behavior is stated. `--safe`, no `postulate` in cone (or any remaining postulate is an explicitly-justified analytic axiom logged in `POSTULATES.md` with co-author sign-off — and flagged as a known gap in the paper).
- **Audit artifact:** `formal/Theorems/Continuity.agda` green + POSTULATES status.
- **Depends on:** E3-S08, E3-S03
- **Estimate:** XL

### E3-S14 — Bridge: Agda definition ↔ Python closed form agree on test vectors
- **Intent:** connect the verified spec to the executable code reviewers will actually run.
- **AC:** a committed set of test instances (incl. the farmer problem) is scored by `hardness_fechado.py`; the same instances are checked against the Agda definition (via evaluation/normalization on rationals, or extracted values), agreeing within a stated tolerance. Divergences are bugs filed against whichever side is wrong.
- **Audit artifact:** `formal/bridge/` test vectors + a CI job comparing both.
- **Depends on:** E3-S08, E4-S05
- **Estimate:** L

### E3-S15 — `POSTULATES.md` ledger + CI postulate-count gate
- **Intent:** make "no hidden assumptions" auditable at a glance.
- **AC:** `formal/POSTULATES.md` lists every `postulate` in the library with justification and owner; a CI check fails if a postulate appears in the dependency cone of any theorem marked "fully formalized." The target end-state is zero postulates behind E3-S09…S12.
- **Audit artifact:** `POSTULATES.md` + green gate.
- **Depends on:** E3-S01
- **Estimate:** M

---

## E4 — Baseline scorers

**Definition of done:** every competitor measure in `PAPER_PLAN.md` §4 is implemented as a scorer with the
same problem schema as `hardness_*`, unit-tested against its published definition/example.

### E4-S01 — Brittleness β(x) scorer (aggregated worst-case)
- **AC:** scorer returns aggregated worst-case violation; unit test reproduces β values for the farmer instance hand-computed in a fixture.
- **Audit artifact:** `baselines/brittleness.py` + tests.
- **Depends on:** E0-S01
- **Estimate:** S

### E4-S02 — NVDIC scorer (Cheng et al. 2017)
- **AC:** reimplements the center/halfwidth normalized violation degree and Total NVDIC from the 2017 definition; a unit test reproduces a worked value derived from the paper's formula on a small fixture.
- **Audit artifact:** `baselines/nvdic.py` + tests + a docstring citing eq. numbers.
- **Depends on:** E0-S01
- **Estimate:** M

### E4-S03 — Radius of robust feasibility + per-solution margin
- **AC:** per-instance RRF and a per-solution feasibility-margin analogue; test against a small closed-form case.
- **Audit artifact:** `baselines/rrf.py` + tests.
- **Depends on:** E0-S01
- **Estimate:** M

### E4-S04 — Chance-constraint feasibility at ε ∈ {0.01,0.05,0.10} and bw-robustness
- **AC:** chance-ε scorer (single-quantile) and a bw-robustness scorer (Roy 2010 / Gabrel–Murat–Wu 2013): fraction of sampled realizations meeting target b subject to floor w, over swept (b,w). Tests on fixtures.
- **Audit artifact:** `baselines/chance.py`, `baselines/bw.py` + tests.
- **Depends on:** E5-S02 (shared sampler)
- **Estimate:** M

### E4-S05 — Weak/strong feasibility label + unified scorer interface
- **AC:** binary weak/strong label (Garajová et al. pipeline) plus a single `score(problem, solution) -> dict` interface all baselines and both `hardness_*` engines implement, so E6 can call them uniformly.
- **Audit artifact:** `baselines/__init__.py` interface + conformance test that every scorer satisfies it.
- **Depends on:** E4-S01…E4-S04
- **Estimate:** M

---

## E5 — Instance generator & ground-truth harness

**Definition of done:** a seeded generator produces interval-LP instances across the design grid, and a
Monte-Carlo harness computes the empirical robustness *ground truth* every measure is judged against.

### E5-S01 — Interval-LP instance generator across the design grid
- **AC:** generates continuous and 0–1 instances varying n, m, density, and width δ ∈ {1,5,10,20,30}%, in both rim (uncertain RHS) and general (uncertain matrix) modes; ≥30 instances per cell; fully seeded; CBC via PuLP for the LP/MIP side.
- **Audit artifact:** `experiments/generate.py` + a committed manifest (hash per instance) and the farmer/plantation worked instances registered as a fixed case study.
- **Depends on:** E0-S03
- **Estimate:** L

### E5-S02 — Scenario sampler over the uncertainty set
- **AC:** draws realizations from the interval box (the shared sampler for bw/chance baselines and ground truth); seeded; supports train/test split for H3.
- **Audit artifact:** `experiments/sampler.py` + reproducibility test (same seed → same draws).
- **Depends on:** E5-S01
- **Estimate:** M

### E5-S03 — Empirical robustness ground truth
- **AC:** Monte-Carlo realized violation rate and expected violation magnitude per solution, with bootstrap CIs; this is the *target*, not a competitor.
- **Audit artifact:** `experiments/ground_truth.py` + CI-bound outputs.
- **Depends on:** E5-S02
- **Estimate:** M

### E5-S04 — Per-solution scorecard dataset
- **AC:** for every (instance, feasible solution), log η (weighted, aggregated, closed-form + sampling), all E4 baselines, and the E5-S03 ground truth into a single tidy table; schema documented.
- **Audit artifact:** `experiments/build_scorecards.py` + a committed Parquet/CSV with a data dictionary.
- **Depends on:** E4-S05, E5-S03
- **Estimate:** M

---

## E6 — Experimental campaign (H1–H6)

**Definition of done:** each hypothesis in `PAPER_PLAN.md` §5 is tested by a seeded script that emits the
figures/tables §6 uses, with the falsification threshold pre-registered *before* running.

> **Pre-registration rule.** For each of H1–H6, commit the falsification threshold (e.g., "η is redundant if
> median Kendall τ vs. NVDIC > 0.95") in `experiments/PREREGISTER.md` *before* running the experiment. The
> commit timestamp is the audit artifact that the threshold was not chosen after seeing results.
> *(R1 note: `experiments/PREREGISTER.md` was renamed `experiments/ANALYSIS_PLAN.md` in E8-S06, and the
> paper now says "analysis plan", not "pre-registered" — the commit timestamp is repository evidence,
> not a third-party registration.)*
>
> **Original plan and amendments.** The text fixed before the runs is not edited after them. Corrections decided after seeing
> results go in a separate, dated section at the end of the plan, labelled as such (the 2026-12-28 amendment on Γ and on the
> radius); that section is not part of what was fixed in advance.
>
> **Correction to the original text, recorded here because that text is not edited (2026-12-28).** Its "Flagged cell" entry calls
> η_agg a deterministic transform of E[S]. It is not: η_agg = 1 − E[S]/B, and B changes with x. The cell shares the numerator
> E[S] with the oracle. It stays flagged and excluded from every claim; no threshold or decision changes.

### E6-S00 — Pre-registration of thresholds & analysis plan
- **AC:** `experiments/PREREGISTER.md` (since E8-S06: `experiments/ANALYSIS_PLAN.md`) fixes, per hypothesis, the metric, the decision threshold, the number of instances per cell (≥30), and the multiple-comparison correction. Committed before E6-S01.
- **Audit artifact:** the committed, dated file.
- **Depends on:** E5-S04
- **Estimate:** S

### E6-S01 — H1 non-redundancy / divergence (headline)
- **AC:** ranks all feasible solutions by η and by each baseline per instance; reports Kendall τ and Spearman ρ distributions; surfaces concrete instances where η and NVDIC/RRF disagree on the top-ranked solution. Decision per pre-registered threshold.
- **Audit artifact:** `experiments/h1_divergence.py` + committed result tables/figures + a short interpretation note.
- **Depends on:** E6-S00
- **Estimate:** L

### E6-S02 — H2 correlation structure (resolution within ties)
- **AC:** Pearson/Spearman of η vs. RRF, vs. empirical violation, vs. weak/strong label; conditioned on strong-only and weak-only subsets to show η discriminates inside each class.
- **Audit artifact:** `experiments/h2_correlation.py` + outputs.
- **Depends on:** E6-S00
- **Estimate:** M

### E6-S03 — H3 out-of-sample predictive validity (strongest evidence)
- **AC:** train/test split of the uncertainty set; rank by each measure on train/closed-form, evaluate realized violation on held-out test; compare η-best vs. baseline-best; win rates + effect sizes with CIs across instances.
- **Audit artifact:** `experiments/h3_oos.py` + outputs + win-rate table.
- **Depends on:** E6-S00
- **Estimate:** L

### E6-S04 — H4 axiom verification (theory ↔ implementation)
- **AC:** numerically verify monotonicity in δ, affine invariance, and η→1/η→0 limits on random instances; confirm closed-form vs. Monte-Carlo agree within bootstrap CIs (the two engines share no code → agreement is a strong correctness check). Cross-links to the E3 Agda theorems they empirically corroborate.
- **Audit artifact:** `experiments/h4_axioms.py` + outputs + TRACEABILITY rows to E3.
- **Depends on:** E6-S00, E3-S09…S13 (for the theory side of the cross-check)
- **Estimate:** M

### E6-S05 — H5 computational behavior (honest scalability)
- **AC:** measure closed-form cost vs. K and m (confirm exponential blow-up), Monte-Carlo cost/accuracy vs. sample size, and the crossover where sampling is the only viable route. Feeds §5 complexity claims.
- **Audit artifact:** `experiments/h5_scaling.py` + runtime figures with seeds + machine spec recorded.
- **Depends on:** E6-S00
- **Estimate:** M

### E6-S06 — H6 weight sensitivity / decision-maker preference
- **AC:** vary constraint weights p_j; show η-orderings change coherently and encode preferences the unweighted baselines cannot.
- **Audit artifact:** `experiments/h6_weights.py` + outputs.
- **Depends on:** E6-S00
- **Estimate:** M

### E6-S07 — Case study on the farmer / plantation-vs-acquisition instance
- **AC:** a narrative worked example using the real instance, showing η's ordering and a concrete decision it changes; numbers come only from committed scripts.
- **Audit artifact:** `experiments/case_study.ipynb` (executed, outputs committed).
- **Depends on:** E6-S01, E6-S03
- **Estimate:** M

---

## E7 — Reproducibility & release

**Definition of done:** a third party can reproduce every number and proof from a clean checkout with one command.

### E7-S01 — One-command full reproduction
- **AC:** `make reproduce` (or a documented script) regenerates all figures/tables from seeds and re-runs `agda --safe`, finishing on committed CI hardware within a stated time budget; outputs diff-match the committed artifacts within tolerance.
- **Audit artifact:** `make reproduce` green in CI + a `REPRODUCE.md` walkthrough.
- **Depends on:** E6 (all), E3 (all)
- **Estimate:** L

### E7-S02 — Archived, citable artifact (code + data + proofs)
- **AC:** tagged release deposited to a DOI-issuing archive (e.g., Zenodo) bundling the repo, the Agda library, seeds, generated datasets, and the built PDF; the paper's reproducibility appendix cites the DOI.
- **Audit artifact:** the DOI + the archived bundle.
- **Depends on:** E7-S01
- **Estimate:** S

### E7-S03 — Final traceability audit
- **AC:** every Proposition/Theorem in the paper resolves to both an E2 proof and a green E3 theorem (or a logged, justified postulate); every H-claim resolves to a committed script + result; the E0-S04 link-checker passes on the submission commit.
- **Audit artifact:** completed `TRACEABILITY.md` + passing link-checker on the tagged commit.
- **Depends on:** E1 (all), E3 (all), E6 (all)
- **Estimate:** M

---

## E8 — Referee revision R1

**Definition of done:** every Major and Minor comment in `docs/Study_of_hardness/REFEREE_REPORT.md`
is closed by a concrete artifact (proof edit, code path, experiment, or manuscript diff) and the
closure table (E8-S19) maps each comment to its artifact.

> **E8 is the active epic; E1–E7 frozen at their landed state. `BACKLOG.md` is the source of truth;
> after E8 lands, mirror to the personal tracking board
> (vault edits happen outside the repo).**
>
> Binding decisions for R1: weighted η (default p_j = 1/m) is the PRIMARY engine — all claims stated
> for it, with the μ_j ≤ 0 hypothesis for monotonicity; aggregated η is a labeled variant computed in
> O(m) via the mean-violation identity; the Agda claim is restated honestly with Lemma 1 mechanized
> over the existing interface; the deliverable is paper+code, so every "pre-registered" becomes
> "analysis plan"; Block A dropped, Block C becomes a statistic row, Block D a short exploratory remark.

### E8-S01 — Proof-layer edits for the weighted-primary reframe
- **AC:** `docs/Study_of_hardness/proofs/*.md` restated for weighted η as primary (p_j = 1/m default, μ_j ≤ 0 monotonicity hypothesis); aggregated identity proof updated to the O(m) mean-violation form.
- **Audit artifact:** the proof diffs + green `tests/test_proofs.py`.
- **Depends on:** —
- **Estimate:** M
- **Status: DONE** (proofs/00,02,03,06,07 updated; green test_proofs).

### E8-S02 — Complexity documentation (09-complexity.md)
- **AC:** a proofs-layer note stating exact costs: per-constraint closed form exponential in K (terms), weighted η linear in m, aggregated η linear in m via the identity, `aggregated_fs` exponential cross-check capped at 12 constraints.
- **Audit artifact:** `docs/Study_of_hardness/proofs/09-complexity.md`.
- **Depends on:** E8-S01
- **Estimate:** S
- **Status: DONE** (proofs/09-complexity.md; HKW 2016 #P citation verified against the paper).

### E8-S03 — New numerical checks in check_proofs.py
- **AC:** `check_proofs.py` asserts the O(m) aggregated path equals the exponential `aggregated_fs` path bit-tight on the goldens, plus the new per-constraint diagnostics (`E_Zplus`, `p_viol`, `int_F`) against independent quadrature.
- **Audit artifact:** extended `check_proofs.py` + mirroring `tests/test_proofs.py` cases, green in CI.
- **Depends on:** E8-S09
- **Estimate:** S
- **Status: DONE** (7 new checks incl. three-way linear==fs==MC identity; mirrored in tests/test_proofs.py).

### E8-S04 — Agda: interface laws + mean-violation identity (Lemma 1)
- **AC:** `formal/` mechanizes Lemma 1 (mean-violation identity) over the existing `RealsWithIntegral` interface; `Everything.agda` imports it; `agda --safe` green; no postulates.
- **Audit artifact:** `formal/MeanViolation.agda` (or equivalent) in the green CI agda job.
- **Depends on:** E8-S01
- **Estimate:** M
- **Status: DONE** (formal/Hardness/MeanViolation.agda + ∫-cong/∫-add/∫-const interface laws; agda --safe green; zero postulates).

### E8-S05 — Honest-claim wording ledger
- **AC:** a ledger of every retired overclaim (banned literal) and its replacement wording, used by the Phase-2 rewrite; the claims-lint banned list (E8-S08) is its executable form.
- **Audit artifact:** the ledger section in the revision notes + `tools/claims_lint.py` banned list.
- **Depends on:** —
- **Estimate:** S
- **Status: DONE** (docs/Study_of_hardness/CLAIMS_LEDGER.md Part 1; executable form in tools/claims_lint.py).

### E8-S06 — ANALYSIS_PLAN rename + R1 statistical specification
- **AC:** `experiments/PREREGISTER.md` → `experiments/ANALYSIS_PLAN.md` via `git mv`; header states the commit timestamp is repository evidence, not a third-party registration; "Statistical specification (revision R1)" fixes the cell-level binomial sign test, Holm step-down, cell-blocked bootstrap CIs, τ₀ ∈ {0.90, 0.95, 0.99} sensitivity, and the formal material-reversal definition. All repo references updated (main.tex handled in E8-S14/S17).
- **Audit artifact:** the rename in git history + `grep -rn PREREGISTER --include='*.py'` empty.
- **Depends on:** —
- **Estimate:** S
- **Status: DONE** (this commit).

### E8-S07 — Seed registry completion + automated audit
- **AC:** `REPRODUCE.md` lists every master seed in the codebase today (h1/h2/h3, case studies, check_proofs) with offset rules, plus an R1 placeholder for h4/block_b/block_d; `tests/test_process.py` asserts every seeded `experiments/*.py` is registered.
- **Audit artifact:** the `REPRODUCE.md` table + the green audit test.
- **Depends on:** —
- **Estimate:** S
- **Status: DONE** (this commit).

### E8-S08 — CI gates: postulate-grep + claims-lint
- **AC:** the agda CI job fails on any `postulate` in `formal/` (grep gate, closing E3-S15); the paper job runs `tools/claims_lint.py` before latexmk and fails on any banned literal without a `CLAIMS-LINT-ALLOW` waiver.
- **Audit artifact:** the two new steps in `.github/workflows/ci.yml` + the lint script + its unit tests.
- **Depends on:** E8-S05
- **Estimate:** S
- **Status: DONE** (this commit; the paper job stays red until the Phase-2 rewrite removes the banned literals — intentional).

### E8-S09 — O(m) aggregated engine path
- **AC:** `hardness_aggregated` computes η_agg = 1 − Σ_j E[Z_j⁺] / Σ_j β_j in O(m); the old exponential body survives as `hardness_aggregated_fs` (≤ 12 active constraints, `mode="aggregated_fs"`); both modes expose per-constraint diagnostics; farmer golden η_agg = 0.7209302325581395 bit-identical on both paths.
- **Audit artifact:** `hardness_fechado.py` diff + green pytest (goldens unchanged).
- **Depends on:** —
- **Estimate:** M
- **Status: DONE.**

### E8-S10 — Misspecified ground truths + head-to-head H4
- **AC:** ground truth re-evaluated under non-uniform scenario distributions (misspecification stress); a new `h4_head_to_head.py` runs the R1 statistical spec (E8-S06) for η vs every baseline, including the Γ/Bertsimas-Sim-style scorer.
- **Audit artifact:** `experiments/h4_head_to_head.py` + committed results + interpretation note.
- **Depends on:** E8-S06
- **Estimate:** L
- **Status: DONE** (sampler.EVAL_DISTS + h4_head_to_head.py + gamma scorer; results/h4_head_to_head.json: eta_w leads every column, CI-separated under the reference measure).

### E8-S11 — Block-B regeneration + signed diagnosis
- **AC:** the Block-B figures regenerate from a committed, seeded script; the signed (not absolute) divergence diagnosis replaces the old presentation; seeds appended to the registry (E8-S07).
- **Audit artifact:** `experiments/block_b.py` + regenerated `figures_blockB/` + registry row.
- **Depends on:** E8-S07, E8-S10
- **Estimate:** M
- **Status: DONE** (experiments/block_b.py; signed law confirmed in both directions in every cell; figures regenerated; registry row).

### E8-S12 — Microgrid iso-cost comparison + cost scorer
- **AC:** the microgrid case study compares candidates at (approximately) equal cost — a cost scorer joins the comparison so the η-reversal is not a cost artifact; claims restated accordingly.
- **Audit artifact:** updated `experiments/case_microgrid.py` + results + note.
- **Depends on:** E8-S07
- **Estimate:** M
- **Status: DONE** (microgrid_isocost_plans + baselines/cost.py; frontier primary panel: eta_w pick = realized best at identical cost; legacy confound rho=1.00 printed).

### E8-S13 — CVRP exact recompute + pool stratification + full-instance tier
- **AC:** CVRP η recomputed exactly where feasible (closed form on the route constraints), the candidate pool stratified (not only near-optimal routes), and a full-instance tier added beyond the subset instances.
- **Audit artifact:** updated `experiments/case_cvrp.py` + suite results + note.
- **Depends on:** E8-S09
- **Estimate:** L
- **Status: DONE** (eta_exact via O(m) path on every pool — sampled conclusions survive, max|Δ|<=0.022 suite-wide; pools 29-43 routes; stratified taus; full-instance tier attempted and reported honestly: exact eta at m=1119 in 85 ms, CBC candidate generation exceeded the host budget; SIROM_BACKEND provenance).

### E8-S14 — Manuscript structural cuts (Blocks A/C/D)
- **AC:** Block A dropped from the paper; Block C reduced to a statistic row in an existing table; Block D reduced to a short exploratory remark; section structure renumbered accordingly.
- **Audit artifact:** the `main.tex` diff + green paper build.
- **Depends on:** E8-S05
- **Estimate:** M
- **Status: DONE** (M0 surgery: 2724->2163 lines; clean cold build).

### E8-S15 — Reframe + ICC positioning
- **AC:** §1–§2 reframed around weighted η as the primary engine and positioned against interval-coefficient-constraint (ICC) literature per the referee; the "closest threat" narrative updated to the data.
- **Audit artifact:** the `main.tex` §1–§2 diff.
- **Depends on:** E8-S14
- **Estimate:** M
- **Status: DONE** (Phase-2 rewrite: abstract/S1/S2 on the MVI framing, ICC-led related work; claims-lint green).

### E8-S16 — Complexity statements + Theorem-1 demotion
- **AC:** the paper's complexity claims match E8-S02 exactly (O(m) aggregated, exponential-in-K per constraint, `aggregated_fs` cap); Theorem 1 demoted to its honest status (proposition/lemma with the μ_j ≤ 0 hypothesis explicit).
- **Audit artifact:** the `main.tex` §4–§5 diff + `tools/claims_lint.py` green on those sections.
- **Depends on:** E8-S02
- **Estimate:** M
- **Status: DONE** (S4 three-computational-problems + Assumption 1 + cost table; Theorem 1 statement compact, proof in App. FS).

### E8-S17 — Data-dependent results prose
- **AC:** §6 rewritten to the R1 results (h4, regenerated Block B, revised case studies) with analysis-plan wording; every number traceable to a committed `results/` artifact.
- **Audit artifact:** the `main.tex` §6 diff + the closure rows referencing each artifact.
- **Depends on:** E8-S10, E8-S11, E8-S12, E8-S13
- **Estimate:** L
- **Status: DONE** (S6.2 head-to-head + W/T/L, S6.3 signed Block B, S6.4 farmer corrected (Step-2/Example-2 arithmetic, 3a/3b models), S6.5 microgrid panels, S6.6 CVRP exact recompute + suite + honest full-tier — all via generated table artifacts; zero DATA-PASS markers remain).

### E8-S18 — Notation & rigor fixes
- **AC:** the referee's notation/rigor minors (symbol collisions, measure-theoretic statements, definition hygiene) fixed across the paper and proofs; one pass, itemized against the Minor list.
- **Audit artifact:** the itemized diff list in the closure table.
- **Depends on:** E8-S01
- **Estimate:** M
- **Status: DONE** (Eq.2/Def.1/single-beta-convention/H-elimination/amsthm/attribution; itemized in CLAIMS_LEDGER.md Part 2).

### E8-S19 — Referee closure table + freeze
- **AC:** a table mapping all 12 Major + 11 Minor comments to their closing artifacts (story, file, commit); all CI gates green including claims-lint on `main.tex`; E8 frozen and mirrored to the Obsidian board.
- **Audit artifact:** the closure table in the revision letter + the green tagged commit.
- **Depends on:** E8-S01…S18
- **Estimate:** M
- **Status: DONE** (closure table: docs/Study_of_hardness/CLAIMS_LEDGER.md; all gates green at freeze; SIROM cited by its published DOI; E8 mirrored to the Obsidian board on 2026-06-10).

---

## E9 — Optimization over hardness (R5 theory core)

**Definition of done:** the manuscript contains a fully verified "Optimization over hardness" section
(quasi-concavity with gluing, the τ-hardness robust counterpart RC(τ) interpolating nominal → Soyster,
maximin via bisection, Charnes–Cooper single-ratio convexity, KKT dual prices and the
criticality-ratio law), every displayed identity re-derived from scratch and asserted by an
executable check, and the seeded harness + tables regenerating every number quoted in prose.

> **Plan of record: `docs/Study_of_hardness/R5_PLAN.md`** (Phase 1). Story numbers below preserve the
> plan's IDs. **Process rule (non-negotiable, from R1–R4):** every displayed identity added or touched
> gets re-derived from scratch and, where possible, asserted *as displayed* by an executable check.
> Mirror E9–E12 to the personal tracking board after landing.

### E9-S10 — Re-derive and harden the draft section
- **Intent:** turn `sections/optimization_over_hardness.tex` (verified prototype draft) into manuscript-grade material.
- **AC:** every displayed identity re-derived (gluing via φ_j(x)=0 ⟺ ĝ_j(x)≤0; criticality-ratio law via ∇(φ/ĝ) = (∇φ − (1−η)ā)/ĝ); hypotheses hardened (closedness of S_j(τ) via lower semicontinuity or restricted to the genuine-uncertainty region citing `prop:continuity`; cone(X°) defined precisely with recovery x\* = y\*/t\*; Slater condition stated for the KKT system); cross-references reconciled to audited labels (`prop:perconstraint` → `prop:cost-perconstraint`; `eq:intF` verified as the ∫F closed form); sum-of-ratios honesty paragraph kept.
- **Audit artifact:** `docs/Study_of_hardness/proofs/11-optimization.md` recording the re-derivations + the section diff (numbered 11: `10-axioms.md` already existed when the plan was written).
- **Depends on:** —
- **Estimate:** M

### E9-S11 — Wire the section into the manuscript
- **AC:** `\input{sections/optimization_over_hardness}` after the properties section and before the computational study; prose §-references renumbered; introduction's contribution list gains a one-paragraph forward pointer (convex superlevel sets, τ-hardness counterpart nominal→Soyster, maximin via bisection, dual prices). latexmk green; zero undefined refs.
- **Audit artifact:** built PDF + the main.tex diff.
- **Depends on:** E9-S10
- **Estimate:** S

### E9-S12 — Bibliography for the optimization section
- **AC:** CharnesCooper1962, Schaible1974, FreundJarre2001, SchaibleShi2003, Dinkelbach1967, RockafellarUryasev2000 appended to `export-data.bib`; page numbers web-verified against publishers; Dinkelbach cited at its mention; no natbib warnings for these keys.
- **Audit artifact:** the bib diff + clean latexmk log.
- **Depends on:** E9-S11
- **Estimate:** S

### E9-S13 — Productionize the verification harness
- **AC:** `experiments/proto_eta_opt.py` promoted to `experiments/eta_opt.py` (seeded config block, JSON artifact `experiments/results/eta_opt.json` with price-of-hardness curve, maximin values, KKT spreads, gradient-oracle error); `make_tables.py` emits `tables/tab_eta_opt.tex` (τ / c\*(τ) / Soyster rows) and `--check` covers it; gate `tests/test_eta_opt.py` asserts PASS flags and that the section's "Worked numbers" match the artifact; prototype deleted after migration.
- **Audit artifact:** `experiments/results/eta_opt.json` + green `tests/test_eta_opt.py`.
- **Depends on:** E9-S10
- **Estimate:** M

### E9-S14 — Microgrid optimization epilogue
- **AC:** `experiments/case_microgrid.py` extended: RC(τ) over a τ-sweep (min capital cost s.t. η_j ≥ τ, both periods) + maximin-η under the iso-cost budget; one figure (cost vs τ, Soyster asymptote marked); 2–3 sentences in §microgrid — the diversified mix *emerges as the optimizer*, λ_j reported showing which stress period prices the protection; figure + table regenerate seeded; text quotes only artifact numbers; `test_tables.py` extended.
- **Audit artifact:** the regenerated figure/table + extended `test_tables.py` green.
- **Depends on:** E9-S13
- **Estimate:** M

### E9-S15 — Exact chance baseline (referee fairness item)
- **AC:** `baselines/chance.py` audited; if sampling-only, exact mode added (grid scale: invert the piecewise-polynomial F_S of `thm:FS` by bracketing + root-finding; CVRP scale: closed-form per-constraint quantiles, K_j = 1); `h4_head_to_head.py` re-run; any "buys its lead with sampling" sentence updated to what the exact implementation shows.
- **Audit artifact:** regenerated h4 artifact + tables; the conclusions diff.
- **Depends on:** —
- **Estimate:** M

### E9-S19 — Phase 1 gate
- **AC:** three CI gates green locally (`agda Everything.agda`; `HARDNESS_EXECUTOR=inline pytest -q`; `latexmk -lualatex main.tex`) + `python experiments/make_tables.py --check`; fresh-checkout regeneration of the new artifacts; commit series referencing E9 story IDs.
- **Audit artifact:** the logged clean run.
- **Depends on:** E9-S10…S15
- **Estimate:** S

---

## E10 — R5 residual referee items & gates

**Definition of done:** all small R5 referee residuals closed in the manuscript and the R5 grep/formula
gates are active in CI (Phases 0 and 4 of `R5_PLAN.md`).

### E10-S00 — Register the R5 plan
- **AC:** Epics E9–E12 with the stories of `R5_PLAN.md` added to this backlog; story IDs referenced in subsequent commit messages; Obsidian reconciliation noted.
- **Audit artifact:** this backlog diff.
- **Depends on:** —
- **Estimate:** S
- **Status: DONE** (this section; Obsidian board mirror pending — vault edits happen outside the repo).

### E10-S01 — Definition 2 parenthetical
- **AC:** the "convention, not a discontinuity" claim replaced by: the case split defines the endpoint value at β_j = 0; `prop:continuity` gives the precise continuity statement and its degenerate exactly-tight exception. No such claim anywhere; latexmk green.
- **Audit artifact:** the main.tex diff.
- **Depends on:** —
- **Estimate:** S

### E10-S02 — Formalize "genuine interval uncertainty"
- **AC:** a numbered Definition immediately after the reference-measure definition (≥ one uncertain term of row j with positive width at x; equivalently Z_j(x) nondegenerate); both existing uses point at it; term defined before first use.
- **Audit artifact:** the main.tex diff.
- **Depends on:** —
- **Estimate:** S

### E10-S03 — Max-entropy phrasing
- **AC:** both max-entropy sites reworded — the fact kept, the philosophical weight dropped ("conventional reference measure, not a claim of objectivity").
- **Audit artifact:** the main.tex diff.
- **Depends on:** —
- **Estimate:** S

### E10-S04 — Demote the top-pick table
- **AC:** the win/tie/loss top-pick table moved to the appendix with ≤ 1 in-text paragraph (ties dominate because worst-case-oriented selectors coincide at the top); `make_tables.py` emission target updated if needed; `test_tables.py` green.
- **Audit artifact:** the diff + green `test_tables.py`.
- **Depends on:** —
- **Estimate:** S

### E10-S05 — Representation-theorem framing
- **AC:** `thm:axioms` presented as "Representation of declared-normalizer severity scores"; A4 explicitly a modeling axiom; a sentence noting (P, β) pairs where β is a declared normalizer rather than the essential supremum. (Referee R5 required fix #2.)
- **Audit artifact:** the main.tex diff.
- **Depends on:** —
- **Estimate:** S

### E10-S06 — Title/subtitle decision
- **AC:** decision recorded; title updated or explicitly deferred. Suggested: "Hardness in Linear Programming under Interval Uncertainty: a Brittleness-Normalized Expected-Violation Measure and its Optimization". Requires Renan's confirmation; does not block other stories.
- **Audit artifact:** the decision note (+ title diff if accepted).
- **Depends on:** —
- **Estimate:** S
- **Status: DONE** (Renan confirmed 2026-06-12: suggested title adopted; main.tex \title updated).

### E10-S40 — Grep gates in CI
- **AC:** a test (or `repro_check.py` extension) failing on `submitted version|revised analysis|the revision computes` in main.tex; failing if `hidelinks` absent; failing on the negated sign pattern near `eta_j'`.
- **Audit artifact:** the gate active and green in CI.
- **Depends on:** E9-S19
- **Estimate:** S

### E10-S41 — Executable formula checks
- **AC:** `proofs/check_proofs.py` asserts the monotonicity law AS DISPLAYED (finite-difference η′ in s vs sign(μ) on both branches; docstring, assertion, and manuscript display textually consistent); gluing check (strong↔exposed segment) and criticality-ratio check added so the proofs gate covers the optimization section.
- **Audit artifact:** green `tests/test_proofs.py` + the three textually consistent artifacts.
- **Depends on:** E9-S13
- **Estimate:** M

### E10-S42 — R5 self-review
- **AC:** every displayed identity in §opt and §η_DR re-derived and recorded (`proofs/10-optimization.md` / `11-dr.md`); full referee checklist from `REFEREE_REPORT_R4_ADJUDICATION.md` Part IV run; every number quoted in prose verified against its artifact; fresh-checkout reproduction; `REPRODUCE.md` updated and tagged only after all boxes tick.
- **Audit artifact:** the committed checklist file with all boxes ticked.
- **Depends on:** E9-S19, E11-S22, E12-S32, E10-S40, E10-S41
- **Estimate:** M

---

## E11 — Distributionally robust hardness η_DR

**Definition of done:** η_DR^κ = 1 − CVaR_{1−1/κ}(Z⁺)/β is a delivered theorem-backed result (not
future work): convexity, gluing, bounds, closed-form evaluation, and an honestly scoped
width-monotonicity statement, all verified by the T7 harness block (Phase 2 of `R5_PLAN.md`;
strongly recommended for a top venue, skippable for a strong-OR venue).

### E11-S20 — The mathematics
- **AC:** for the density band Q_κ = {Q ≪ P_ref : dQ/dP_ref ≤ κ}, sup_Q E_Q[Z⁺] = CVaR_{1−1/κ}(Z⁺) under P_ref (Rockafellar–Uryasev); proved and re-derived: (i) convexity of x ↦ CVaR(Z_j(x)⁺); (ii) gluing survives (CVaR of Z⁺ = 0 ⟺ ĝ ≤ 0), so superlevel convexity, RC_DR(τ), maximin hold verbatim; (iii) φ ≤ φ^κ ≤ β hence η_DR ≤ η, equality as κ→1, η_DR = 1 ⟺ strong feasibility; (iv) closed form via piecewise-polynomial F_Z (VaR by per-piece root-finding, tail integral via ∫F machinery, Θ(2^K)); (v) width-monotonicity attempted — scoped honestly if the sign law does not carry. New subsection with appendix proofs; positioning sentence vs Wiesemann–Kuhn–Sim-style DRO with web-verified citations.
- **Audit artifact:** `proofs/12-dr.md` + the manuscript subsection (numbered 12: `11-optimization.md` is the E9-S10 record).
- **Depends on:** E9-S19
- **Estimate:** L

### E11-S21 — Verification block T7
- **AC:** `experiments/eta_opt.py` extended: exact CVaR vs MC of the extremal density (κ on the worst 1/κ tail); convexity segments for φ^κ; η_DR ≤ η; κ→1 limit; RC_DR(τ) solve on the farmer. T7 PASS in the artifact; gate extended.
- **Audit artifact:** `experiments/results/eta_opt.json` T7 block + green gate.
- **Depends on:** E11-S20, E9-S13
- **Estimate:** M

### E11-S22 — Limitation paragraph rewrite
- **AC:** the reference-measure limitation in §Discussion points to η_DR as a delivered result; remaining honesty: Q_κ is itself centered on P_ref; abstract gets at most one clause about η_DR.
- **Audit artifact:** the discussion diff.
- **Depends on:** E11-S20
- **Estimate:** S

---

## E12 — Cut to venue weight

**Definition of done:** main text ≤ 40 pp before appendices (realistically ≤ 45 total), abstract
≤ 180 words around four claims, one main case study, prose register neutral (Phase 3 of `R5_PLAN.md`).

### E12-S30 — Farmer to appendix
- **AC:** a 1-page worked calculation (Examples 2 + 3a only) stays in the main text (inside the optimization epilogue or §closed-form); the rest (full model, Example 3b, long CDF display) moves to an appendix; main-text farmer ≤ 1.5 pp.
- **Audit artifact:** the diff + page-count note.
- **Depends on:** E9-S19
- **Estimate:** M

### E12-S31 — One main case study + abstract rewrite
- **AC:** microgrid (with the E9-S14 epilogue) stays in the main text; CVRP keeps the reframed claim ("scalable scoring + non-redundancy on generated route pools, not end-to-end robust routing") and compresses; breadth table may move to appendix; abstract rewritten around ≤ 4 claims (definition/ICC relation; exact evaluation + complexity; optimization theory; empirical complementarity), ≤ 180 words; Agda reduced to one sentence in §reproducibility; final page count recorded.
- **Audit artifact:** the diff + recorded page count.
- **Depends on:** E12-S30, E9-S14
- **Estimate:** M

### E12-S32 — Prose register sweep
- **AC:** remaining self-commentary (`plainly|honest|not hidden|not a slogan|deliberately`) neutralized — content kept, rhetoric dropped; grep count in main.tex ≤ 2.
- **Audit artifact:** the grep output + diff.
- **Depends on:** E12-S31
- **Estimate:** S

---

## E13 — R6: cut, sharpen, reposition

**Definition of done:** the R6 referee verdict (major revision, borderline positive; *zero
mathematical findings*) absorbed by subtraction, reordering, and rewording only — identity rebuilt
around the convexity theorem, precision qualifiers in place, main text ≤ 45 pp.

> **Plan of record: `docs/Study_of_hardness/R6_PLAN.md`.** Strategic rule: **ADD NOTHING** — no new
> theorems, experiments, or ambiguity sets; the only permitted new computation is the B1 Step-6
> witness, and only if a counterexample exists. Process rule unchanged: re-derive any displayed
> identity touched. Mirror to the Obsidian board after landing.

### E13-A1 — Contribution statement rebuilt around the convexity theorem
- **AC:** "novelty is narrow / lies in the denominator" framing replaced by the thesis statement (convex superlevel sets despite the ratio; the score becomes a constraint system); intro names exactly THREE main results (representation/calibration; convex superlevel sets; RC(τ) + η_DR) with everything else explicitly supporting; latexmk green.
- **Audit artifact:** the intro diff.

### E13-A2 — Self-normalized-ICC positioning sentence
- **AC:** the endogenous-budget sentence (η_j ≥ τ ⟺ E[Z_j⁺] ≤ (1−τ)β_j(x)) present in §2 positioning AND the §opt opening; no claim that ICC sets are non-convex; the dial/endpoint distinction stated truthfully.
- **Audit artifact:** the two diffs + the re-derivation note in `proofs/11-optimization.md`.

### E13-A3 — Related-work subsection §2.4
- **AC:** "Convex risk constraints, fractional programming, and distributionally robust counterparts" exists with the four positioning paragraphs (ICC/chance convexity; CVaR + density band; fractional programming; robust-counterpart interpolation); every §opt concept has a §2 home; new bib entries web-verified; no orphan cites.
- **Audit artifact:** the section diff + verified bib.

### E13-A4 — Abstract rewrite
- **AC:** ≤ 180 words; four claims; Charnes–Cooper carries the exposed positive-denominator-slab qualifier (also in contributions); the DR limitation sentence verbatim ("does not remove the reference-measure commitment; robustifies it within a likelihood-ratio band"); no Agda/CI/top-pick/case-study specifics.
- **Audit artifact:** the abstract diff + word count.

### E13-B1 — Superlevel theorem as the centerpiece (six-step proof + Step-6 remark)
- **AC:** proof restructured into six labeled steps; Step-6 remark committed only in the form the re-derivation supports (the plan's drafted nonconvexity claim is FALSE for positive affine normalizers — the union stays convex; weakened phrasing required); re-derivation recorded in `proofs/11-optimization.md`; T8 only if a witness exists (it does not).
- **Audit artifact:** the proofs-note record + section diff.

### E13-B2 — Exact-oracle sweep + separation spec
- **AC:** all "convex program" sites qualified as exact-oracle convex programs (no conic/tractable-reformulation reading); the three-case separation oracle spec at RC(iii); cut constant term re-derived ((∇φ_j(x̄)−(1−τ_j)ā_j, E[b_j 1{Z>0}]−(1−τ_j)b̲_j)) and recorded.
- **Audit artifact:** the diffs + proofs-note record.

### E13-B3 — Dual-price precision
- **AC:** no unconditional dual-price prose; interpretation conditioned on regular optima as stated in the theorem.

### E13-B4 — Numerical verification demoted from contributions
- **AC:** contributions list contains mathematics only; one sentence in §reproducibility (Agda already scoped there).

### E13-B5 — Register sweep
- **AC:** "earns its keep" → formal normalization-essential sentence; "never present this system" → formal scope statement; "named tension/named and managed" neutralized; `plainly|honest|not hidden|not a slogan|deliberately` ≤ 2 legitimate uses.

### E13-C1 — §closed-form compression
- **AC:** one figure in main text; K=2 worked example + remaining figures + implementation notes to appendix; §4 ≤ 6 pp.

### E13-C2 — Experiments keep-list
- **AC:** main text keeps divergence table, one head-to-head pair, microgrid (with RC(τ) epilogue), compact CVRP; farmer ≤ 1.5 pp (audit R5-S30), top-pick one sentence (audit R5-S04), artifact discussion + runtime remark compressed; study ≤ 7 pp; `make_tables --check` green.

### E13-C3 — Final length
- **AC:** page count recorded; ≤ 45 pp main-text goal; if above, priority cuts applied (aggregate-CDF statement → pointer; §2 history; microgrid legacy panel) or deviation justified in close-out.

### E13-D1 — Grep gates extended
- **AC:** gates forbid `lies in the denominator|earns its keep|never present this|named and managed`; abstract must contain "likelihood-ratio band"; green.

### E13-D2 — Close-out
- **AC:** three CI gates + pytest + make_tables --check + fresh-checkout build; abstract re-read against sections; `R6_CLOSEOUT.md` ticks reviewer items 1–8 and A–D with resolving commits.

### E13-D3 — BACKLOG/Obsidian
- **AC:** this section; Obsidian mirror flagged (vault edits outside the repo).
- **Status: DONE** (this registration; mirror pending).

---

## E14 — R7: final polish — formalize, rebalance, audit

**Definition of done:** the R7 verdict (*major revision, positive*; seven execution items) absorbed
1:1. That round reported no mathematical findings; the later Lean formalization did find errors in
the statements, which the paper now corrects, so the round is not evidence that the mathematics
was right. The R7 plan and close-out notes are no longer kept in the repository. **No new theory** except the extracted gluing lemma (a
refactor of the existing proof, freshly re-derived). The story every edit serves: *a normalized
expected-violation score; its superlevel sets are convex; therefore a new robust counterpart
family.*

- **E14-P1** — §2.6 rewritten to the same three-result hierarchy as the intro; "narrow" deleted.
- **E14-P2** — reporting-vs-design paragraph at intro + §opt; Definition 2 amended ("reporting
  measure"); abstract consistent (vector-based counterpart).
- **E14-P3** — Lemma `lem:opt-gluing` extracted (hypothesis cites `lem:opt-cvx`(iv) only),
  theorem proof invokes it, TikZ schematic added; harness T2/gluing checks unchanged and green;
  derivation entry in `proofs/11-optimization.md` (the plan's `10-` path; ours is numbered 11).
- **E14-P4** — "What `exact' means" computational-model paragraph after RC(τ); cross-cited with
  `rem:sharpP`.
- **E14-P5** — abstract: "extends to a likelihood-ratio-band distributionally robust variant";
  ≤ 180 words.
- **E14-P6** — main-text study cut ≥ 25% in pages (keep: divergence + target-functional pair +
  microgrid w/ epilogue + compact CVRP); before/after counts in the close-out; no quoted-number
  changes; `make_tables --check` green.
- **E14-P7** — Theorem 2 demoted rhetorically (kept mathematically); Agda one line; aggregate-CDF
  pointer; total ≤ 60 pp goal, actual recorded; hierarchy consistent in
  abstract/intro/§2.6/conclusion.
- **E14-P8** — body-tone grep clean outside the introduction.
- **E14-P9** — zero undefined refs on a fresh build; no hardcoded section/appendix numbers.
- **E14-P10** — CVRP opening names the aggregated engine, cross-refs the engine table and
  `rem:agg-nonmono`.
- **E14-P11** — grep gates extended (forbid the narrow/unqualified-DR phrases; require
  `likelihood-ratio-band` in the abstract); close-out ticking 4.1–4.8 and 5.1–5.4; all
  gates + fresh-checkout build.

---

## Coverage check against `PAPER_PLAN.md`

| Plan element | Covered by |
|---|---|
| §1 one-sentence contribution / three defenses | E1-S02, and the whole program |
| §2 positioning table & verified citations | E1-S03 |
| §3 paper structure §1–8 | E1 (all) |
| §4 axioms upgraded to Propositions | E2 (all) + E3 (mechanized) + E1-S05 |
| §5 H1–H6 experiments | E6-S01…S06 |
| §4 baselines (brittleness, NVDIC, RRF, chance-ε, bw, weak/strong, ground truth) | E4 (all) + E5-S03 |
| §4 instance families & grid | E5-S01 |
| §5 statistical hygiene / pre-registration | E6-S00 + E5-S01 (≥30/cell) |
| §6 risk pre-emptions | folded into H1 (E6-S01), H2 (E6-S02), H5 (E6-S05) |
| §7 next steps 1–6 | E1-S03 (cites), E2/E3 (proofs), E4 (baselines), E5 (generator+ground truth), E6-S01 (H1 first), E1-S07 |
| Agda formal verification (user request) | **E3 (all)** + E2 as its source of truth + E3-S14 code bridge |
| Verifiable/auditable everything (user request) | **E0** (CI, ADRs, repro manifest, traceability) + per-story audit artifacts |

---

## Suggested execution order (first 6 weeks)

1. **E0-S01, E0-S02** — CI + ADR log (everything depends on green builds).
2. **E3-S01** — Agda reals/integration go/no-go (longest lead time; decide early).
3. **E2-S01, E2-S02, E2-S07** — model + first proofs (boundedness, Irwin–Hall) to unblock E3.
4. **E4-S01, E5-S01, E5-S02** — brittleness + generator + sampler (unblock experiments).
5. **E4-S02…S05, E5-S03/S04** — remaining baselines + ground truth + scorecards.
6. **E6-S00 → E6-S01** — pre-register, then run **H1** (the make-or-break result) first.

Parallel track throughout: **E3-S02 → E3-S03 → …** the Agda library, since E3-S03 (integration) is the
single biggest risk and should start the moment the foundation (E3-S01) is fixed.
