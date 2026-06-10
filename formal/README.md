# `formal/` — Agda formalization of hardness

Machine-checked formalization of the hardness measure η and its analytical properties
(backlog **Epic E3**). The green `agda --safe` build of this library is the audit artifact for
the theory: every property the paper claims (§4) is intended to type-check here with no hidden
assumptions (see `POSTULATES.md`).

## Layout

| Path | Backlog | Purpose |
|---|---|---|
| `hardness-formal.agda-lib` | E3-S01 | Library config; depends on `standard-library`, builds with `--safe`. |
| `Everything.agda` | E3-S01 | Imports every module so one command type-checks the whole library. |
| `Smoke.agda` | E3-S01 | Toolchain smoke test — confirms Agda + stdlib build in CI. |
| `Reals/Interface.agda` | E3-S02/S03 | The reals + integral foundation as an abstract `record` (zero postulates; `--safe`): `OrderedField` (algebraic layer) + `RealsWithIntegral` (`sup`, `∫`, and the ∫ laws incl. `∫-cong`/`∫-add`/`∫-const`). Downstream theorems are parameterised by it. |
| `Reals/Rational.agda` | E3-S02 | `ratOF : OrderedField` over agda-stdlib's exact ℚ — the algebraic layer discharged against a meaningful carrier. |
| `Reals/Trivial.agda` | E3-S01 | Degenerate one-point `RealsWithIntegral` instance; instantiation witness for both downstream theorems. NOT the intended reals. |
| `Hardness/Bounded.agda` | E3-S09 | Theorem 1: `η-bounded` — η F β ∈ [0,1] (abstract skeleton of paper Proposition 1). |
| `Hardness/MeanViolation.agda` | E3 / Lemma 1 | Theorem 2: `mvi` — the complementarity half of the paper's mean-violation identity (η = 1 − E[Z⁺]/β, stated subtraction-free); the Fubini step stays a numerical check in `check_proofs.py`. |
| `POSTULATES.md` | E3-S15 | Assumption ledger — currently zero axioms; explains the record/module-parameter design and how instances discharge it. |

## Build locally

Requires Agda and `agda-stdlib` registered as `standard-library` (see versions pinned in
`.github/workflows/ci.yml` and `REPRODUCE.md`).

```sh
cd formal
agda --safe Everything.agda
```

A successful run prints nothing and exits 0. CI runs exactly this.

## Status

The reals and integral are an abstract `record` (`Reals/Interface.agda`, zero axioms) that downstream
modules take as a parameter, per `docs/adr/0002-agda-reals-foundation.md`. **Two theorems** are proved
against it (`η-bounded`, `mvi`), both postulate-free. The algebraic layer is discharged against ℚ
(`Reals/Rational.agda`); the analytic layer (`sup`, `∫` on a meaningful carrier) is still open
(E3-S03 — the highest-risk story), so the only full `RealsWithIntegral` instance remains the
degenerate one-point model and both theorems are *relative* to the interface. See `POSTULATES.md`
for the honest ledger.
