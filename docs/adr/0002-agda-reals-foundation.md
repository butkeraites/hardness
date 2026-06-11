# 2. Agda foundation for the real-analysis formalization

- **Status:** Accepted (foundation strategy); provider selection pending the spike below
- **Date:** 2026-06-05
- **Deciders:** Butkeraites, Salles Neto, Lodwick
- **Backlog:** E3-S01 (the go/no-go gate for Epic E3)

## Context

Epic E3 mechanizes the hardness measure η and its §4 properties in Agda. Unlike a typical formalization,
η is genuinely analytic: it needs

1. an ordered-field of **reals** ℝ with comparison and basic algebra;
2. a **supremum** of a continuous function over a box (brittleness β = worst-case violation, E3-S02);
3. a **definite integral** `∫₀¹` with linearity, monotonicity, and 0/1 bounds (the brittleness-normalized
   CDF integral that *is* η, E3-S03); and
4. **continuity** arguments in the data (E3-S06 / E3-S13).

Agda's analysis ecosystem is thinner and less centralized than Lean's `mathlib`. The single biggest risk
in the whole program is that a usable definite integral may not exist off the shelf and must be built.
This ADR fixes the *strategy* and defines the go/no-go that unblocks the rest of E3.

### Options considered

| Option | Reals? | Integral? | Maturity / maintenance | Notes |
|---|---|---|---|---|
| **agda-stdlib only** | No reals (has ℕ, ℤ, ℚ) | No | Very mature, actively maintained | Not viable as the analytic foundation. **Kept as the base layer** for the toolchain and the ℚ-valued code bridge (E3-S14), where the Python closed form is exact over rationals. |
| **Bishop-style constructive reals** (Z. Murray, *Constructive Analysis in the Agda Proof Assistant*, arXiv:2205.08354) | Yes (Bishop reals, Cauchy-complete, sequences/series) | Partial / not a general definite integral | Research artifact; maintenance/version-tracking uncertain | Closest purpose-built constructive-analysis dev in plain Agda; strong reference even if not adopted wholesale. |
| **agda-unimath** (UniMath community) | Yes (Cauchy/Dedekind reals; active real-analysis work incl. monotone maps on closed intervals) | Not a Riemann/Lebesgue ∫ yet (as of 2026) | Large, actively maintained, curated | Univalent foundations; heavier import surface and its own Agda-version cadence. Primary candidate for the reals + order + sup layer. |
| **Cubical Agda + `agda/cubical`** | Reals constructible via Cauchy completion / HITs | No standard ∫ | Maintained, experimental | Buys univalence/HITs we do not obviously need; adds build complexity. |
| **TypeTopology** (Escardó et al.) | Reals/analysis fragments | No general ∫ | Maintained | Useful reference for constructive order/continuity. |

Across every option, a general definite integral over [0,1] is **not** available off the shelf; (2)–(4)
above are at least partly our own work regardless of provider.

## Decision

Adopt an **interface-first** strategy with a provider chosen by a timeboxed spike.

1. **Interface layer (done).** `formal/Reals/Interface.agda` declares the exact signature the development
   needs — ℝ, order, `sup`, `∫`, and their monotonicity/bound lemmas — as the fields of an abstract
   `record RealsWithIntegral`. Downstream modules are *parameterised* by a value of this record, so the work
   (E3-S04 onward) starts immediately and is insulated from the provider choice. Crucially this uses **no
   `postulate`s**: `--safe` forbids them, and a record of typed hypotheses is both legal under `--safe` and a
   stronger audit guarantee (zero axioms). See `formal/POSTULATES.md` (E3-S15).

2. **Base layer (decided).** `agda-stdlib` (`standard-library`) is the base dependency: it provides ℕ/ℤ/ℚ
   for the toolchain smoke test and, importantly, the **exact rational arithmetic** used by the E3-S14
   bridge to the Python closed form.

3. **Provider for reals + sup (recommended, to confirm in spike).** Target **agda-unimath** for the ℝ,
   order, and supremum layer (E3-S02), on the strength of its active maintenance and existing real-analysis
   content; keep Murray's Bishop reals as the fallback provider and as a correctness reference.

4. **Integral (build).** Because no provider ships a usable `∫₀¹`, we **construct a constructive definite
   integral** over [0,1] on the chosen reals (E3-S03), proving the linearity/monotonicity/bound lemmas the
   η proofs consume. This is accepted as the program's highest-risk task.

### Go / no-go (E3-S01 acceptance)

A **2-week spike** must, by its end:

- build a chosen reals provider under `agda --safe` in CI alongside the existing `Smoke.agda`; and
- provide **at least the order + `sup` fields** of `RealsWithIntegral` (E3-S02) from that provider — i.e. a
  partial instance covering everything except `∫`.

- **Go (full real analysis, the stated goal):** the above succeeds → proceed to E3-S03 and build the
  integral, completing the instance with the `∫` fields.
- **No-go (foundation infeasible in budget):** if no provider builds cleanly or the order/`sup` fields
  cannot be constructed, the contingency is recorded here and the paper's formalization claim is scoped to
  the **algebraic/combinatorial core** that does not need `∫` — boundedness (E3-S09), the Irwin–Hall
  inclusion–exclusion CDF (E3-S05), and the monotone *ordering* results — with the analytic facts left as
  the still-abstract record fields and flagged as such. This contingency would be its own superseding ADR.

### Spike log (E3-S01)

**2026-06-05 — mechanism verified; provider build still open; interface under-specification found.**
A first slice of the spike landed and type-checks green under `agda --safe` in CI:

- `formal/Hardness/Bounded.agda` — the **first downstream theorem** written against the abstract record
  (`η F β ∈ [0,1]` from the integral laws; the abstract skeleton of Proposition 1 / E3-S09). Confirms
  theorems can be written and checked against the interface, parameterised and postulate-free.
- `formal/Reals/Trivial.agda` — the **first concrete instance** (one-point `⊤` model), with
  `Hardness.Bounded` applied to it. Confirms the "construct an instance, apply the theorem" wiring works
  end to end.

This validates the **interface-first mechanism** (the core bet of this ADR). Two findings:

1. **The `sup`/`∫` laws are too weak — interface fix required before the real instance.** The trivial
   model satisfies *every* current law, because a constant operator passes `∫-mono`/`∫-nonneg`/`∫-bounded-1`
   and `sup-mono` (they are all weak inequalities). So the interface as written does not yet pin down the
   integral or supremum. Before constructing the agda-unimath/Bishop instance, E3-S02/S03 must add
   **pinning laws** — e.g. `∫` of the constant `1ℝ` equals `1ℝ`, `∫` strictly positive on strictly
   positive integrands, `sup` an *upper bound* and a *least* one — and a **non-triviality axiom**
   (`0ℝ ≢ 1ℝ`, or an apartness) to exclude collapse models. Tracked as a refinement of E3-S02/S03.
2. **Provider build remains the open go/no-go item.** This slice used only `agda-stdlib`; it does **not**
   yet build `agda-unimath`/Bishop reals, nor construct the order + `sup` fields from a *meaningful* carrier
   (the `⊤` witness is degenerate by design). That — the actual provider spike — is the next step and the
   real go/no-go gate. Status: **mechanism GO; provider PENDING.**

**2026-06-05 (cont.) — algebraic layer discharged against a real provider (stdlib ℚ).**
Local Agda was installed (Homebrew 2.8.0 + stdlib v2.4) so the formal work is no longer CI-iterated
blind. With it, the interface was **layered** and the algebraic half discharged against a meaningful
carrier:

- `Reals/Interface.agda` now splits into `OrderedField` (carrier, order, field ops, order laws — the
  completeness-*independent* layer) and `RealsWithIntegral`, which nests an `OrderedField` and adds the
  analytic `sup`/`∫` fields. The `RealsWithIntegral` surface is unchanged (`open OrderedField … public`),
  so downstream theorems need no edit.
- `Reals/Rational.agda` — **`ratOF : OrderedField` built from `Data.Rational`** (ℝ = ℚ, exact arithmetic,
  genuine decidable total order). Every law is a stdlib lemma; `--safe`, zero postulates. Non-degenerate
  (`0ℚ ≢ 1ℚ`), unlike the `⊤` witness. Green under the CI Agda 2.6.4.3 gate.

So the **order + field fields of E3-S02 are now discharged from a real number system**, not assumed.
What remains of the original go/no-go: `sup` and `∫` (the analytic layer). Note `sup : (ℝ → ℝ) → ℝ`
over *arbitrary* functions is not constructible even on a complete reals — a further interface
refinement (sup of a *bounded/located* family; the pinning laws from finding 1) is needed before the
analytic instance. Status: **algebraic layer GO (ℚ); analytic layer (sup/∫) PENDING the interface
refinement + a complete-reals/integration provider.**

Toolchain note: CI's `setup-agda` tops out at Agda 2.7.0.1, so CI stays on 2.6.4.3 while local dev runs
2.8.0; the `formal/` code is kept within the common stdlib API subset (see `REPRODUCE.md`).

**2026-06-10 — interface refinement (equational pinning laws) + second downstream theorem (Lemma 1,
complementarity half).** Part of the major-revision response: the paper's formalization claim is
restated honestly, and the load-bearing mean-violation identity is mechanized over the interface.

- `Reals/Interface.agda` — `RealsWithIntegral` gains three equational fields, the first slice of the
  pinning-law refinement called for by finding 1: `∫-cong` (pointwise congruence — stands in for
  function extensionality, unavailable under `--safe`), `∫-add` (additivity), and `∫-const`
  (`∫ (λ _ → c) ≡ c`). `OrderedField` is untouched (still no negation).
- `formal/Hardness/MeanViolation.agda` — the **second downstream theorem**: `mvi`, the
  complementarity form of paper Lemma 1 (`η_j = 1 − E[Z_j⁺]/β_j`). Stated subtraction-free —
  `η F β + M F G β ≡ 1ℝ` whenever `F t + G t ≡ 1ℝ` pointwise — and proved from exactly the three new
  laws (`sym ∫-add`, then `∫-cong` on the complementarity hypothesis, then `∫-const 1ℝ`).
  Scope is explicit in the module header: the Fubini/layer-cake identification of `G` with the
  normalized expected-violation integrand (`proofs/02-recovery.md`) is *not* mechanized; it stays a
  numerical check in `check_proofs.py`.
- `Reals/Trivial.agda` — supplies the three new fields (all `refl` on the one-point carrier) and an
  end-to-end `mvi`-on-`trivialR` witness next to the existing boundedness one. Notably the trivial
  model **still satisfies the new pinning laws** (everything collapses to `tt ≡ tt`), confirming
  finding 1's remaining half: only non-triviality (`0ℝ ≢ 1ℝ` / apartness) and the `sup`
  least-upper-bound laws will exclude collapse models.

Status update: **mechanism GO; algebraic layer GO (ℚ); equational ∫ laws specified and consumed by a
real theorem; analytic instance (sup/∫ on a meaningful carrier) still PENDING** — both downstream
theorems remain relative to the interface until that instance lands.

## Consequences

- Downstream Agda work is unblocked today: modules compile against `Reals/Interface.agda` while the
  provider question is settled — now demonstrated, not just asserted (see Spike log).
- The assumption ledger makes the exact remaining hypotheses auditable at a glance, and the CI gate
  (E3-S15, `grep` for `postulate`) keeps the library axiom-free — a theorem can only depend on the analytic
  facts by taking the record as an explicit parameter, never silently.
- Choosing a provider pins an Agda/stdlib version; the spike may require bumping the versions in
  `.github/workflows/ci.yml` and `REPRODUCE.md`. That bump is expected and tracked.
- Building the integral ourselves is real risk; isolating it behind the interface means a slip there does
  not block the combinatorial theorems (E3-S05, E3-S09), preserving partial, auditable progress.

## References

- Z. Murray, *Constructive Analysis in the Agda Proof Assistant*, arXiv:2205.08354 — https://arxiv.org/abs/2205.08354
- agda-unimath — https://github.com/UniMath/agda-unimath/ and https://unimath.github.io/agda-unimath/
- `agda/cubical` — https://github.com/agda/cubical
- M. Escardó, *HoTT/UF in Agda* (TypeTopology) — https://martinescardo.github.io/HoTT-UF-in-Agda-Lecture-Notes/
- agda-stdlib — https://github.com/agda/agda-stdlib
