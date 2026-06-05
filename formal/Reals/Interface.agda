{-# OPTIONS --safe #-}

-- The *intended interface* of the real-analysis foundation for the hardness
-- formalization (backlog stories E3-S02 reals/suprema, E3-S03 integral).
--
-- DESIGN NOTE. `--safe` forbids `postulate`, by design: a postulate is an
-- unchecked axiom, exactly the kind of hidden assumption the audit gate exists to
-- reject. So instead of postulating ℝ and ∫, we package the foundation as a
-- *record* — an abstract structure with carrier, operations, and the laws we
-- need as fields. Downstream theorems are written in a module parameterised by a
-- value of this record (`module … (R : RealsWithIntegral) where open RealsWithIntegral R`).
--
-- Consequences:
--   * The whole library stays `--safe` with ZERO postulates (the strongest
--     auditable claim: no axioms at all, only explicit typed hypotheses).
--   * "Discharging the assumptions" (E3-S02/S03) means *constructing an instance*
--     of this record from a concrete reals development (see ADR 0002). A theorem is
--     "fully formalized" once it is applied to a real instance, not an assumed one.

module Reals.Interface where

-- | The ordered-field carrier and its order laws (E3-S02). This is the
--   *algebraic* layer: everything the hardness theory needs that does NOT depend
--   on completeness or analysis. It is genuinely constructible over a concrete
--   number system, so it is split out as its own record — a concrete instance is
--   `Reals.Rational.ratOF`, built from agda-stdlib's exact rationals ℚ.
record OrderedField : Set₁ where
  field
    ℝ        : Set
    _≤_      : ℝ → ℝ → Set
    0ℝ 1ℝ    : ℝ
    _+_ _*_  : ℝ → ℝ → ℝ

    ≤-refl   : ∀ {x}     → x ≤ x
    ≤-trans  : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    +-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
    0≤1      : 0ℝ ≤ 1ℝ

-- | A real ordered field equipped with the two analytic operations the hardness
--   measure needs: a supremum (for brittleness β, the worst-case violation) and a
--   definite integral over [0,1] (the brittleness-normalised CDF integral that is η).
--
--   It is layered on top of `OrderedField`: providing a `RealsWithIntegral` means
--   supplying an `OrderedField` plus the analytic fields. The algebraic half is
--   already dischargeable (see `Reals.Rational`); the analytic half (`sup`, `∫`)
--   is the remaining, completeness-dependent work (E3-S03, ADR 0002).
record RealsWithIntegral : Set₁ where
  field
    orderedField : OrderedField
  open OrderedField orderedField public
  field
    ----------------------------------------------------------------------
    -- Supremum over the unit box (E3-S02): defines brittleness β,
    -- the worst-case constraint violation over the uncertainty set.
    ----------------------------------------------------------------------
    sup      : (ℝ → ℝ) → ℝ
    sup-mono : ∀ {f g} → (∀ x → f x ≤ g x) → sup f ≤ sup g

    ----------------------------------------------------------------------
    -- Definite integral over [0,1] (E3-S03): the brittleness-normalised
    -- integral of the violation CDF that defines hardness η.
    ----------------------------------------------------------------------
    ∫           : (ℝ → ℝ) → ℝ                               -- ∫₀¹ f
    ∫-mono      : ∀ {f g} → (∀ x → f x ≤ g x) → ∫ f ≤ ∫ g
    ∫-nonneg    : ∀ {f}   → (∀ x → 0ℝ ≤ f x) → 0ℝ ≤ ∫ f
    ∫-bounded-1 : ∀ {f}   → (∀ x → f x ≤ 1ℝ) → ∫ f ≤ 1ℝ
