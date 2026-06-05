# E2 — Formal axioms & mathematical proofs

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
| `03-monotonicity.md` | E2-S04 | Width-monotonicity with sign condition: η↓ iff nominal feasible, reverses otherwise | E3-S11 | draft |
| `04-affine.md` | E2-S05 | η invariant under positive scaling & variable rescaling; NOT translation; aggregated needs *uniform* scaling | E3-S12 | draft |
| `05-continuity.md` | E2-S06 | η continuous off the degenerate set $D_j$ (zero-width & exactly tight); β=0 boundary characterized by sign of $L_j$ | E3-S13 | draft |
| `06-irwin-hall.md` | E2-S07 | Generalized Irwin–Hall CDF + $\int_0^T F$ via inclusion–exclusion | E3-S05 | draft |

> **Load-bearing reformulation.** `02-recovery.md` Lemma 0 proves the *mean-violation identity*
> $\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$, which drives both recovery and monotonicity. Worth lifting
> into `main.tex` §4 as a stated lemma.

> **Corrections logged for the paper.** Two informal §4 claims are sharpened by these proofs and
> must carry their hypotheses in `main.tex`:
> - `03-monotonicity.md`: "$\mathcal V_1\subset\mathcal V_2\Rightarrow\eta_2\le\eta_1$" holds **only**
>   for nominally feasible solutions; it reverses when the midpoint violates.
> - `04-affine.md`: η is invariant under *scalings*, **not** translations; aggregated-η needs
>   *uniform* scaling. Any unqualified "affine invariance" claim is false.
> - `05-continuity.md`: continuity holds off a degenerate corner $D_j$ (zero-width, exactly-tight
>   constraint), not unconditionally.
>
> Exactly the kind of gap the E2-before-E3 sequencing exists to surface.

**Not yet written** (remaining E2 stories): `07-aggregated.md` (E2-S08, aggregated CDF of
$S=\sum_j Z_j^+$), `08-mc-consistency.md` (E2-S09, Monte-Carlo estimator).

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
