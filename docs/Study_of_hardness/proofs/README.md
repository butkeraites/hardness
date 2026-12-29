# E2 — Formal axioms & mathematical proofs

> **Status.** The proofs of record are now the Lean 4 ones in `lean/`; Table `tab:lean` of `../main.tex`
> links each numbered statement of the paper to its file and name. The notes below are the earlier
> pen-and-paper working record. Where they and the paper differ, the paper is right: labels such as
> `thm:FS`, `cor:agg-linear` and `prop:cost-perconstraint` are now remarks, marked as not formalized.

Pen-and-paper proofs of the §4 properties of hardness. **E2 is the human-readable source of
truth that E3 (Agda) mechanizes** (`BACKLOG.md` Epic E2). Sequencing rule: an E2 proof is
written and reviewed *before* its matching E3 theorem; if formalization exposes a gap, the E2
proof is fixed and re-reviewed.

Notation is locked to `../main.tex` §3 and to `hardness_fechado.py` (see `00-model.md` §6).

| File | Story | Statement | Mechanized by | Status |
|---|---|---|---|---|
| `00-model.md` | E2-S01 | Model, objects, assumptions (A1)–(A5), β, η | E3-S06/S08 | draft |
| `01-boundedness.md` | E2-S02 | $\eta(\vec{x})\in[0,1]$ (weighted & aggregated) | E3-S09 | draft |
| `02-recovery.md` | E2-S03 | Limits: η=1 ⟺ strongly feasible; η→0 infimum. Mean-violation identity (MVI) | E3-S10 | draft |
| `03-monotonicity.md` | E2-S04 | Width-monotonicity — **weighted engine only**, η↓ iff nominal feasible (reverses otherwise); aggregated engine is **not** monotone | E3-S11 | draft |
| `04-affine.md` | E2-S05 | η invariant under positive scaling & variable rescaling; NOT translation; aggregated needs *uniform* scaling | E3-S12 | draft |
| `05-continuity.md` | E2-S06 | η continuous off the degenerate set $D_j$ (zero-width & exactly tight); β=0 boundary characterized by sign of $L_j$ | E3-S13 | rewritten (R4 cleanup: coupling + dominated convergence; Irwin–Hall route retired from the proof) |
| `06-irwin-hall.md` | E2-S07 | Generalized Irwin–Hall CDF + $\int_0^T F$ via inclusion–exclusion | E3-S05 | draft |
| `07-aggregated.md` | E2-S08 | Exact CDF of $S=\sum_j Z_j^+$ via nested inclusion–exclusion; $\int_0^B F_S$; aggregate MVI | E3-S07 | draft |
| `08-mc-consistency.md` | E2-S09 | Sampling estimator → η a.s. (Glivenko–Cantelli); $\sqrt N$ CLT for the bootstrap; sample-max caveat | — | draft |

> **Load-bearing reformulation.** `02-recovery.md` Lemma 0 proves the *mean-violation identity*
> $\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$, which drives both recovery and monotonicity. Worth lifting
> into `main.tex` §4 as a stated lemma.

> **Corrections logged for the paper.** Two informal §4 claims are sharpened by these proofs and
> must carry their hypotheses in `main.tex`:
> - `03-monotonicity.md`: "$\mathcal V_1\subset\mathcal V_2\Rightarrow\eta_2\le\eta_1$" holds **only**
>   for the **weighted** engine and **only** for nominally feasible solutions (it reverses when the
>   midpoint violates). The **aggregated** engine is *not* width-monotone at all — a ratio of sums,
>   $\approx40\%$ of nominally-feasible instances violate it (caught by a 2026-06-05 adversarial audit;
>   CI had been testing only the weighted single-constraint path).
> - `04-affine.md`: η is invariant under *scalings*, **not** translations; aggregated-η needs
>   *uniform* scaling. Any unqualified "affine invariance" claim is false.
> - `05-continuity.md`: continuity holds off a degenerate corner $D_j$ (zero-width, exactly-tight
>   constraint), not unconditionally.
>
> Exactly the kind of gap the E2-before-E3 sequencing exists to surface.

**All nine single-property/derivation proofs (E2-S01–S09) are drafted.** Remaining E2 work is the
**internal referee pass (E2-S10)** — a co-author who did not write each proof signs the table below.

> **Note, 2026-12-29.** The paper has a single author, so no co-author signs this table; its rows stay
> pending. The proofs of record are the Lean 4 ones (see Status above).

> **Recurring tool.** The mean-violation identity $\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$ and its
> aggregate form $\eta=1-\mathbb{E}[S]/B$ (`02-recovery.md`, `07-aggregated.md`) drive six of the nine
> proofs and the sampling estimator. Strong candidate to headline §4 of the paper.

## Numeric cross-checks

`check_proofs.py` verifies the stated closed forms against the implementation they claim to
match (the proofs assert agreement with `hardness_fechado.py`; this script makes that falsifiable):

```sh
python docs/Study_of_hardness/proofs/check_proofs.py
```

It checks (IH-F) and (IH-∫) against `GeneralizedUniformSum`, and the boundedness bound
$\eta\in[0,1]$ on randomized instances plus the farmer problem.

## Referee sign-off (E2-S10)

A co-author who did **not** write a given proof signs off via the proof-review checklist
(assumptions used? gaps? edge cases? matches code?). One row per proof; every raised issue is
resolved or logged inline under the proof's "Notes for referee".

| Proof | Reviewer | Date | Verdict | Issues |
|---|---|---|---|---|
| `00-model.md` | — | — | pending | — |
| `01-boundedness.md` | — | — | pending | — |
| `02-recovery.md` | — | — | pending | — |
| `03-monotonicity.md` | — | — | pending | — |
| `04-affine.md` | — | — | pending | — |
| `05-continuity.md` | — | — | pending | — |
| `06-irwin-hall.md` | — | — | pending | — |
| `07-aggregated.md` | — | — | pending | — |
| `08-mc-consistency.md` | — | — | pending | — |
