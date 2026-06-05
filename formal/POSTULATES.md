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
- **Instances of `RealsWithIntegral` constructed:** 0 (the abstract interface exists; no concrete reals
  development is wired in yet).
- **Theorems fully formalized (applied to an instance):** none yet.
- **Next:** execute ADR 0002 to pick a provider, then build an instance — order/`sup` first (E3-S02),
  then the integral (E3-S03).
