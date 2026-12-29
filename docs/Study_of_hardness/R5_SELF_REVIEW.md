# R5 self-review checklist (E10-S42)

**Date:** 2026-06-12. **Branch:** `r5-theory-core`. **Plan of record:** `R5_PLAN.md`.
**Process rule honored:** every displayed identity added or touched in R5 was re-derived from
scratch and adversarially verified by independent referee agents; records in
`proofs/11-optimization.md` (17 findings, 6 errors — all resolved) and `proofs/12-dr.md`
(10 findings, 1 statement error + 1 latent code bug — all resolved). Where possible the
identity is asserted *as displayed* by an executable check (`check_proofs.py` monotonicity FD
+ gluing + criticality gradient; `eta_opt.py` T1–T7; `make_tables.py --check`;
`tests/test_eta_opt.py` / `test_tables.py` prose gates).

## Part IV of `REFEREE_REPORT_R4_ADJUDICATION.md`, item by item

### Must fix (before any resubmission)
- [x] **Sign law** (`sign η_j'(s) = sign(μ_j)` at all display sites + harness docstring) —
  fixed in R4; R5 adds the CI grep gate (`tests/test_process.py::test_monotonicity_sign_law_not_negated`)
  and the η_DR generalization proves the law again by an independent route (quantile
  representation), passing 12/12 FD sign checks (T7f).
- [x] **Trichotomy display** — fixed in R4 (recovery restated as the strong-feasibility
  endpoint; η∈(0,1) explicitly does not classify weak feasibility).
- [x] **Support display** (missing $x_i$) — fixed in R4; R5's Definition `def:genuine`
  formalizes the per-term width-at-$x$ condition the fix relies on.
- [x] **Revision-history language stripped** — 0 grep hits; now CI-gated
  (`test_no_revision_history_prose_in_manuscript`).
- [x] **Abstract rewritten** — R5-S31: four claims, 180 words, η=1 qualifier present, one
  η_DR clause, no Agda.
- [x] **`hidelinks`** — present; CI-gated (`test_hidelinks_present`).

### Necessary for the top-tier claim
- [x] **One canonicity result** — two delivered: Theorem `thm:axioms` (representation of
  declared-normalizer severity scores, reframed per R5 fix #2) and Theorem `thm:eta-dr`
  (η_DR as a theorem, the adjudication's "cheapest given Lemma 1" route — with the sign law
  carrying over, beyond what was asked).
- [x] **Declared target loss + normalized-magnitude oracle** — in place since R4
  (three ground-truth families; declared target functionals).
- [x] **Exact chance-quantile baseline** — exact since R4 Claim 7; re-audited in R5
  (E9-S15): F_S inversion at grid scale, per-constraint exact quantiles + Bonferroni at
  scale, MC retained as cross-check; no stale prose.
- [x] **Coupling proof of continuity** — in place (pre-R5 commit `f949e48`).
- [x] **Defensive register removed** — R5-S32 sweep; remaining count 2 in `main.tex`
  (both content-bearing "deliberately different model" guards), 0 in the section file.

### Recommended
- [x] **Engine comparison table** — present (weighted vs aggregated, with the
  "represented (Thm)" row updated in R5-S05).
- [x] **Agda demoted from abstract** — absent from the abstract; one short clause in each
  contribution list; one sentence-scale scope statement in the reproducibility appendix
  (R5-S31).
- [x] **Subtitle disambiguating "hardness"** — adopted (Renan, 2026-06-12): "Hardness in
  Linear Programming under Interval Uncertainty: A Brittleness-Normalized Expected-Violation
  Measure and its Optimization".
- [x] **Farmer compressed, microgrid promoted** — R5-S30 (farmer ≈1 p. in main text, rest in
  Appendix `app:farmer`) + R5-S14 (microgrid optimization epilogue: the diversified mix
  emerges as the maximin optimizer; dual prices identify the summer peak).
- [x] **CVRP claim reframed in its opening** — retained verbatim through the S31
  compression ("scoring candidate routes, not generating them").
- [x] **One full-size scored instance** — the A-n32 full tier (m=1119/2111; 85 ms exact
  scoring; heuristic pool), now in Appendix `app:cvrp`.

## R5's own required fixes (referee R5 verdict)
- [x] **Optimization over hardness as a core contribution** — §`sec:opt-hardness`:
  superlevel convexity with gluing, RC(τ) interpolating nominal→Soyster, maximin via
  bisection with an exact certificate, Charnes–Cooper single-ratio convexity, KKT dual
  prices, criticality-ratio law; plus the new globally-valid generated-cut result. All
  re-derived, adversarially verified, and numerically gated (T1–T6).
- [x] **Representation framing of `thm:axioms`** (R5 required fix #2) — E10-S05.
- [x] **η_DR developed** — Theorem `thm:eta-dr` + Appendix `app:dr-proof` + T7; limitation
  (i) and future-work item rewritten (E11-S22).
- [x] **Residual items** — Definition 2 parenthetical (S01); `def:genuine` (S02);
  max-entropy phrasing (S03); top-pick table demoted (S04).

## Numbers-vs-artifacts verification (the make_tables --check class)
- [x] `make_tables.py --check`: all 11 tables regenerate byte-identical (incl. the new
  `tab_eta_opt`, `tab_microgrid_opt`).
- [x] `tests/test_eta_opt.py`: T1–T7 PASS flags; §opt worked numbers (Soyster 156,050; gap
  0.16%; τ\*=0.957; 7% budget; spread 0.12%) and §η_DR RC_DR curve (116,143 / 147,545 /
  155,199) quoted from the artifact.
- [x] `tests/test_tables.py::test_microgrid_epilogue_quotes_match_artifact`: τ\*=0.837,
  z\*=(23.1, 19.5), solar share 0.52, prices (130.6, 0.0), Soyster 108.7.
- [x] `tests/test_proofs.py`: 20 checks incl. the new gluing + criticality-gradient gates;
  farmer regression values pinned.

## Gates at freeze (this commit)
- [x] `agda Everything.agda` — green (local 2.8.0; CI pins 2.6.4.3, `formal/` unchanged in R5).
- [x] `HARDNESS_EXECUTOR=inline pytest -q` — 88 passed.
- [x] `latexmk -lualatex main.tex` — 69 pp (main text pp. 1–50, appendices 51–69),
  0 undefined references/citations; claims-lint clean.
- [x] Fresh-checkout reproduction — detached worktree: `eta_opt.py`,
  `case_microgrid.py` regenerate artifacts byte-identical; `make_tables --check` clean
  (run logged in the E9-S19 and E10-S42 commits).
- [x] `REPRODUCE.md` — eta_opt seed-registry row added (E9-S13); no other toolchain change.

## Open items, deliberately not closed here
- **Page budget** — main text is 50 pp against the plan's ≤40 target after the prescribed
  cuts (the R5 round itself added ~9 pp of theory). Further cuts need unprescribed surgery
  on §§2–5 or the remaining study subsections — Renan's call.
- **Tag + Obsidian mirror** — tagging deferred until the branch is reviewed and merged
  (cross-cutting DoD: PR review by a co-author; note of 2026-12-29: the paper has a single author); the Obsidian board mirror of E9–E12 happens
  outside the repo.
