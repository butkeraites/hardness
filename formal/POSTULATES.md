# Assumption ledger (backlog E3-S15)

**Current count of `postulate`s in `formal/`: 0.** The library is `--safe` with no axioms.

## How assumptions are represented

`--safe` forbids `postulate`, by design — a postulate is an unchecked axiom, the exact thing the audit
gate exists to reject. So the real-analysis foundation is **not** postulated. It is an abstract structure:
the record `RealsWithIntegral` in `Reals/Interface.agda`, whose fields are the carrier ℝ, its operations,
and the order/`sup`/`∫` laws the hardness proofs consume.

Downstream theorems live in a module parameterised by a value of that record:

```agda
module Theorems.Bounded (R : RealsWithIntegral) where
  open RealsWithIntegral R
  -- η is bounded, proved using only the fields of R
```

This means every dependency on the reals/integral is an **explicit, typed hypothesis**, not a hidden
axiom. The CI gate for this story is simply: `grep -REn "^[[:space:]]*postulate\b" formal/` returns
nothing (matching the keyword in statement position, so prose mentions of "postulate" don't trip it).

## Discharging the assumptions

"Discharging" no longer means replacing a postulate; it means **constructing an instance** of
`RealsWithIntegral` from a concrete reals development (the provider chosen in `docs/adr/0002`). A theorem
counts as **fully formalized** once it is *applied to a real instance*, not merely proved relative to the
abstract record.

| Interface field group | Provided by | Backlog | Owner |
|---|---|---|---|
| `ℝ`, `0ℝ`, `1ℝ`, `_+_`, `_*_`, `_≤_`, order laws | the foundation library chosen in ADR 0002 | E3-S02 | — |
| `sup`, `sup-mono` (supremum over the unit box, for β) | construct + prove on that carrier | E3-S02 | — |
| `∫`, `∫-mono`, `∫-nonneg`, `∫-bounded-1` (integral over [0,1]) | construct + prove (highest-risk task) | E3-S03 | — |
| `∫-cong` (pointwise congruence — stands in for function extensionality, unavailable under `--safe`) | construct + prove (with `∫`) | E3-S03 | — |
| `∫-add` (additivity — the linearity fragment Lemma 1 needs) | construct + prove (with `∫`) | E3-S03 | — |
| `∫-const` (`∫ (λ _ → c) ≡ c` — the constant pinning law called for by the spike finding) | construct + prove (with `∫`) | E3-S03 | — |

## Status

- **Open postulates:** 0.
- **Downstream theorems against the interface:** 2 —
  - `Hardness.Bounded.η-bounded` (`η F β ∈ [0,1]`, the abstract skeleton of Proposition 1 / E3-S09),
    parameterised by the record, postulate-free;
  - `Hardness.MeanViolation.mvi` (the **complementarity half of paper Lemma 1**, the mean-violation
    identity `η_j = 1 − E[Z_j⁺]/β_j` stated as `η F β + M F G β ≡ 1` for pointwise-complementary `F`,
    `G` — subtraction-free because `OrderedField` has no negation), parameterised by the record and
    axiom-free. The identification of `G` with the normalized expected-violation integrand (the
    Fubini step of `proofs/02-recovery.md`) is **not** mechanized; it remains a numerical check in
    `check_proofs.py`.
- **Interface is now layered:** `OrderedField` (algebraic) + `RealsWithIntegral` (adds `sup`/`∫`).
- **Equational pinning laws added** (the refinement called for by the spike finding): `∫-cong`,
  `∫-add`, `∫-const` are now fields of `RealsWithIntegral`. They are what `mvi` consumes.
- **`OrderedField` instances constructed:** 1 **meaningful** — `Reals.Rational.ratOF`, ℝ = ℚ from
  agda-stdlib (exact arithmetic, genuine decidable order, `0ℚ ≢ 1ℚ`). The order + field fields of E3-S02
  are now **discharged against a real provider**, not assumed. All laws are stdlib lemmas; zero postulates.
- **`RealsWithIntegral` instances constructed:** 1, **degenerate** — `Reals.Trivial.trivialR` (one-point
  `⊤` model), a consistency/instantiation witness only. No `sup`/`∫` from a real carrier yet.
- **Theorems fully formalized (applied to a *meaningful* `RealsWithIntegral`):** none yet — the analytic
  layer (`sup`, `∫`) still has only the degenerate witness. **The interface still admits degenerate
  models**: on the one-point carrier every law (including the new `∫-cong`/`∫-add`/`∫-const`)
  degenerates to `tt ≡ tt`, so the pinning laws alone do not exclude collapse. Both theorems are
  therefore *relative* to the interface, not yet grounded in a meaningful analytic model.
- **Open finding (remaining):** excluding collapse models still needs a non-triviality axiom
  (`0ℝ ≢ 1ℝ`, or an apartness) and `sup` least-upper-bound laws; AND `sup : (ℝ → ℝ) → ℝ` over
  arbitrary functions is not constructible even on complete reals — `sup` must be restricted to a
  bounded/located family before the analytic instance.
- **Next:** finish the analytic-interface refinement (non-triviality, `sup` laws/restriction), then
  build a complete-reals + integration provider (agda-unimath/Bishop, ADR 0002) to construct
  `sup`/`∫` on top of an `OrderedField` like `ratOF`.
