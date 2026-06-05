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
- **Instances of `RealsWithIntegral` constructed:** 1, but **degenerate** — `Reals.Trivial.trivialR`
  (one-point `⊤` model), a consistency/instantiation *witness*, not a meaningful reals development. No
  agda-unimath/Bishop instance yet.
- **Theorems fully formalized (applied to a *meaningful* instance):** none yet (the `⊤` witness is
  degenerate; see ADR 0002 spike log).
- **Spike finding:** the `sup`/`∫` laws are too weak — the trivial model satisfies all of them, so the
  interface under-specifies the analytic operators. E3-S02/S03 must add pinning laws (`∫ (const 1ℝ) ≡ 1ℝ`,
  positivity, `sup` least-upper-bound) and a non-triviality axiom (`0ℝ ≢ 1ℝ`).
- **Next:** strengthen the interface per the finding, then execute the provider build (agda-unimath/Bishop)
  to construct order/`sup` from a real carrier (E3-S02), then the integral (E3-S03).
