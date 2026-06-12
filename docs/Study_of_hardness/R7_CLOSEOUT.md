# R7 close-out (E14-P11)

**Date:** 2026-06-12. **Branch:** `r7-final-polish`. **Plan of record:** `R7_PLAN.md`.
**Rules honored:** no new theory except Lemma `lem:opt-gluing` — a refactor of the existing
Step-5 argument, freshly re-derived in `proofs/11-optimization.md` ("R7 re-derivation"), its
hypothesis supplied by `lem:opt-cvx`(iv) and nothing else. No experiment re-runs; no
quoted-number changes (prose-vs-artifact gates green throughout). The R7 referee report file is
not in the repository (items cited via the plan's labels); commit it alongside R1–R4 if
available.

## Reviewer items 4.1–4.8 and 5.1–5.4

| Item | Story | Resolution |
|---|---|---|
| 4.1 (hierarchy) | P7 | Three-result hierarchy now consistent in **abstract, intro, §2.6, conclusion**; Theorem 2 explicitly supporting in role ("legitimizes the functional form; the optimization theory does not depend on it" added after its discussion); Agda one line in §repro; aggregate-CDF statement already pointer-form |
| 4.2 (§2.6) | P1 | Rewritten to the same three results in the same order as the intro; the word "narrow" deleted (CI-gated) |
| 4.3 (reporting vs design) | P2 | The distinction paragraph at the intro (where the weighted form is declared) AND the §opt opening; Definition 2 amended to "the paper's *reporting* measure … design formulations use the per-constraint vector"; abstract already speaks in the per-constraint form ($\eta_j\ge\tau$) |
| 4.4 (Theorem 3 unmissable) | P3 | Lemma `lem:opt-gluing` extracted with proof; theorem's Step 5 now *invokes* it ($D=\mathbb R^n_+$, $h=\hat g_j$, $\psi=\psi_\tau$; hypothesis = lem:opt-cvx(iv)); TikZ schematic `fig:opt-gluing` added with the mixed segment visibly crossing at the marked dot (coordinates corrected from the plan's draft: $x_2=(2.85,2.0)$ inside the exposed branch, crossing dot $(2.2,1.6)$, label at pos 0.71); harness T2 + `check_gluing` unchanged and green |
| 4.5 (computational model) | P4 | "What `exact' means" paragraph after RC(τ): deterministic closed-form evaluation, NOT polynomial-time bit-complexity (Θ(2^K), #P-hard), NOT a rational closed form (the DR quantile solve named); cross-cited both ways with `rem:sharpP` |
| 4.6 (abstract DRO) | P5 | "the theory extends to a likelihood-ratio-band distributionally robust variant"; the limitation sentence kept verbatim; abstract 180 words (≤180 ✓); CI-gated |
| 4.7 (empirical compression) | P6 | **Study section: 13.0 pp → ~9.4 pp ≈ 28% reduction** (§8 moved from p.46 to p.42). Kept in main text: divergence + the rate/normalized table pair + microgrid with the RC(τ) epilogue + compact CVRP. Moved to appendices: within-class/scope notes, calibration narrative (per the plan's reproducibility-pointer instruction), the shortfall-CDF figure, the Set-A box-plot figure. Compressed (no number changes): protocol, interpretable-reversal, head-to-head intro + five observations, target functionals, microgrid intro/instance/confound/Γ-aside/NVDIC/exactness/epilogue prose, CVRP opening/protocol/audit/results/suite summary, top-pick to two sentences. `make_tables --check` green; all prose-vs-artifact gates green |
| 4.8 (demotions) | P7 | See 4.1; numerical-verification already out of contribution lists (R6-B4) |
| 5.1 (body tone) | P8 | Grep clean outside the introduction; the intro's "not a one-piece sublevel argument" retained (reviewer tolerates it there) |
| 5.2 (cross-refs) | P9 | Fresh build: 0 undefined references/citations; no hardcoded `§N`/`Appendix X` literals (grep clean — all produced by `\ref`) |
| 5.3 (aggregate vs weighted in CVRP) | P10 | CVRP opening: routes scored by the *aggregated* engine ($O(m)$, Corollary `cor:agg-linear`), explicitly a different object from the weighted reporting score, non-inheritance of width monotonicity cited (`rem:agg-nonmono`), engine table cross-referenced (`tab:engines`) |
| 5.4 (length) | P7 | **Main text 43 pp** (was 46 at R7 start; appendices from p.44). **Total 67 pp — the ≤60 goal is not reached**: the P6 cut is partly relocation (the audit-trail appendices absorb what the main text sheds), and deleting appendix material would weaken the artifact trail the earlier rounds were credited for. Genuine prose deletions this round ≈ 2 pp; the new lemma + schematic add ~1 pp of required material. Deviation recorded; if 60 total is hard, the candidates are appendix-side (e.g. dropping the legacy panel or the magnitude companion entirely) — Renan's call |

## Gates at freeze

- `agda Everything.agda` green; `HARDNESS_EXECUTOR=inline pytest -q` **95 passed** (new R7
  gates: banned `narrow`/unqualified-DRO phrases; hyphenated `likelihood-ratio-band` required
  in the abstract); `latexmk` 67 pp, 0 undefined refs/cites; `make_tables.py --check` clean;
  `repro_check.py` OK; `claims_lint.py` clean.
- Abstract word count: 180. Page map at freeze: §1 p.1, §2 p.4, §3 p.8, §4 p.12, §5 p.19,
  §6 p.23, §7 p.33, §8 p.42, §9 p.43, appendices pp.44–67.
- BACKLOG E14 registered; Obsidian mirror pending (vault edits outside the repo).
