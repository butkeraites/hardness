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

-- | A real ordered field equipped with the two analytic operations the hardness
--   measure needs: a supremum (for brittleness β, the worst-case violation) and a
--   definite integral over [0,1] (the brittleness-normalised CDF integral that is η).
record RealsWithIntegral : Set₁ where
  field
    ----------------------------------------------------------------------
    -- Ordered field carrier (E3-S02)
    ----------------------------------------------------------------------
    ℝ        : Set
    _≤_      : ℝ → ℝ → Set
    0ℝ 1ℝ    : ℝ
    _+_ _*_  : ℝ → ℝ → ℝ

    ≤-refl   : ∀ {x}     → x ≤ x
    ≤-trans  : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    +-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
    0≤1      : 0ℝ ≤ 1ℝ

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
