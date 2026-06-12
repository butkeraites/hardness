# R6 close-out (E13-D2)

**Date:** 2026-06-12. **Branch:** `r6-cut-sharpen` (stacked on `r5-theory-core`, PR #7).
**Plan of record:** `R6_PLAN.md`. **Strategic rule honored:** nothing added — no new theorems,
no new experiments, no new ambiguity sets; T8 was *not* added (see B1 below: the candidate
counterexample does not exist). No displayed identity was touched except as restatement; the
two places the plan's own drafts contained new mathematics were re-derived first and corrected
(recorded in `proofs/11-optimization.md`, "R6 re-derivations").

Note: the R6 referee report itself is not in the repository; reviewer items are cited below by
the labels `R6_PLAN.md` assigns them. If the report file becomes available it should be
committed alongside the R1–R4 reports.

## Reviewer items, as mapped by the plan

| Item | Requirement | Resolution | Commit |
|---|---|---|---|
| D (hierarchy) | visible hierarchy of three main results | Intro rebuilt: thesis paragraph ("the central mathematical fact") + exactly three main results (representation/calibration; convex superlevel sets; RC(τ)+η_DR), all else explicitly supporting; conclusion summary mirrors it (and now includes the optimization theory, which the old list omitted) | A-phase, C-phase |
| 2 (self-normalized ICC, "essential") | the endogenous-budget sentence at §2 and §opt | Present at both sites. Deviation per the process rule: the drafted "cannot recover strong feasibility at any finite ρ" contrast is not clean (exogenous ICC also reaches Soyster at ρ=0); the committed sentence states endogeneity, the dimensionless bounded dial with exact endpoints, and the two-branch gluing geometry — honoring the plan's own AC ("no claim that ICC sets are non-convex") | A-phase |
| 5 (DR qualifier) | the limitation sentence verbatim in the abstract | "This does not remove the reference-measure commitment; it robustifies it within a likelihood-ratio band." — present, CI-gated (`test_abstract_contains_dr_qualifier`) | A-phase, D-phase |
| 6 (CC slab qualifier) | Charnes–Cooper claimed only on the exposed positive-denominator slab | In the abstract and in the contributions paragraph | A-phase |
| A (oracle spec) | the three-case separation oracle stated | Inserted at Theorem RC(iii) with the cut constant re-derived: $(\nabla\phi_j(\bar x)-(1-\tau_j)\bar a_j,\ \mathbb E[b_j\mathbf 1\{Z_j(\bar x)>0\}]-(1-\tau_j)\underline b_j)$ — matches the plan's coefficients | B-phase |
| six-step proof | superlevel theorem proof in labeled steps | Steps 1–6 labeled; Step 6 wrap-up points at the new Remark `rem:opt-gluing` | B-phase |
| Step-6 remark | "why the gluing needs the denominator" | **Weakened per the plan's own fallback**: re-derivation shows positive-affine exogenous normalizers give *convex* superlevel sets (single sublevel sets; even the union form stays convex — crossing point strictly interior to the exposed sublevel set). The committed remark states the truthful content: exogenous normalizers make convexity immediate; the theorem's content is that convexity survives the vanishing denominator; endogeneity buys calibration and the dial, not convexity. No nonconvexity asserted without a witness; no T8 | B-phase |
| keep-list (experiments) | divergence + one head-to-head pair + microgrid w/ epilogue + compact CVRP in main | Done; Block-B grid, Γ competitor, magnitude companion, and microgrid legacy panel moved to Appendix `app:study-extra` with a one-paragraph bridge; top-pick was already one paragraph + appendix (R5) | C-phase |
| register | "earns its keep", "never present this", "named and managed", "lies in the denominator" | All gone; the reviewer's formal normalization-essential sentence carried by `rem:opt-gluing`; the semi-infinite-system scope is now a formal statement; CI-gated (`test_no_r6_banned_phrases`) | B/D-phase |

## Phase-by-phase ACs

- **A1** ✓ three main results named; "narrow novelty" framing gone; build green.
- **A2** ✓ both sites; no ICC-nonconvexity claim; re-derivation recorded.
- **A3** ✓ §2.4 "Convex risk constraints, fractional programming, and distributionally robust
  counterparts" with the four positioning paragraphs; bib web-verified (Prekopa1995,
  BayraksanLove2015, AvrielDiewertSchaibleZang2010, BenTalElGhaouiNemirovski2009; BenTal2013,
  WiesemannKuhnSim2014, KleinHaneveld2006, CC/Schaible/Dinkelbach/FJ/SS already present); no
  orphan cites (0 undefined citations in the build).
- **A4** ✓ abstract exactly 180 words; slab + DR qualifiers present; no
  Agda/CI/top-pick/case-study specifics.
- **B1** ✓ six steps + weakened remark + re-derivation record; **B2** ✓ exact-oracle phrasing
  at the RC and CC statements (the §2.1 historical "convex programs" about Soyster/Ben-Tal
  refers to other work and is untouched); oracle spec + re-derived constant; **B3** ✓
  regular-optima conditioning at both dual-price sites; **B4** ✓ contributions lists are
  mathematics only, verification sentence lives in the reproducibility appendix; **B5** ✓
  banned formulas gone, register tokens at the permitted 2.
- **C1** ✓ §4 ≈ 6 pp (worked example + implementation notes → `app:closedform-notes`, one
  figure kept). **C2** ✓ keep-list honored, `make_tables --check` green, no quoted number
  changed. **C3** — main text **46 pp** (from 51; appendices from p. 47, 67 pp total).
  **Deviation recorded:** the ≤45 goal is one page short after all three priority cuts
  (aggregate-CDF prose, §2 history, legacy panel) plus the conclusion-summary and
  future-directions compressions; the next page would come from keep-listed material
  (microgrid epilogue figures, divergence tables) or §5/§6 theory, which the plan's
  ADD-NOTHING/keep-list discipline protects. Renan's call if 45 is hard.
- **D1** ✓ gates active and green (banned phrases; `likelihood-ratio band` required in the
  abstract, whitespace-normalized).
- **D2** ✓ this file; abstract re-read claim-by-claim against its backing (each of the 13
  abstract claims maps to a theorem, definition, or table: def:hardness/def:refmeasure;
  lem:mvi+§2.4; thm:axioms+prop:recovery; §4 closed forms; rem:sharpP; cor:agg-linear;
  thm:opt-quasiconcave; thm:opt-rc; thm:opt-maximin; thm:opt-ratio; thm:eta-dr; §7;
  §3-reading/tables).
- **D3** ✓ E13 registered in BACKLOG; Obsidian mirror pending (vault edits outside the repo).

## Gates at freeze

- `agda Everything.agda` green; `HARDNESS_EXECUTOR=inline pytest -q` **93 passed**;
  `latexmk` 67 pp, 0 undefined refs/cites; `make_tables.py --check` clean;
  `repro_check.py` OK; `claims_lint.py` clean; fresh-checkout build verified.
- No experiment re-run; no quoted number changed (the prose-vs-artifact gates pin this).
