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

## Status

- **Open postulates:** 0.
- **Downstream theorems against the interface:** 1 — `Hardness.Bounded.η-bounded` (`η F β ∈ [0,1]`,
  the abstract skeleton of Proposition 1 / E3-S09), parameterised by the record, postulate-free.
- **Interface is now layered:** `OrderedField` (algebraic) + `RealsWithIntegral` (adds `sup`/`∫`).
- **`OrderedField` instances constructed:** 1 **meaningful** — `Reals.Rational.ratOF`, ℝ = ℚ from
  agda-stdlib (exact arithmetic, genuine decidable order, `0ℚ ≢ 1ℚ`). The order + field fields of E3-S02
  are now **discharged against a real provider**, not assumed. All laws are stdlib lemmas; zero postulates.
- **`RealsWithIntegral` instances constructed:** 1, **degenerate** — `Reals.Trivial.trivialR` (one-point
  `⊤` model), a consistency/instantiation witness only. No `sup`/`∫` from a real carrier yet.
- **Theorems fully formalized (applied to a *meaningful* `RealsWithIntegral`):** none yet — the analytic
  layer (`sup`, `∫`) still has only the degenerate witness.
- **Open finding:** the `sup`/`∫` laws are too weak (the trivial model satisfies all of them) AND
  `sup : (ℝ → ℝ) → ℝ` over arbitrary functions is not constructible even on complete reals. Before the
  analytic instance, the interface needs pinning laws (`∫ (const 1ℝ) ≡ 1ℝ`, positivity, `sup`
  least-upper-bound) and a restriction of `sup` to a bounded/located family.
- **Next:** refine the analytic interface per the finding, then build a complete-reals + integration
  provider (agda-unimath/Bishop, ADR 0002) to construct `sup`/`∫` on top of an `OrderedField` like `ratOF`.
