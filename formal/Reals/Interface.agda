{-# OPTIONS --safe #-}

-- The *intended interface* of the real-analysis foundation for the hardness
-- formalization (backlog stories E3-S02 reals/suprema, E3-S03 integral).
--
-- Every name below is a POSTULATE: a typed placeholder standing in for a theorem
-- the chosen foundation library must provide (or that we must prove). Postulates
-- are accepted under `--safe`, but each one is a *debt*: it is recorded in
-- formal/POSTULATES.md and must be discharged — replaced by a real proof or by an
-- imported library lemma — before any theorem that depends on it (E3-S09..S13)
-- may be marked "fully formalized".
--
-- This module exists so the rest of the development can be written against a
-- stable signature *now*, while the foundation decision (ADR 0002) is executed.

module Reals.Interface where

------------------------------------------------------------------------
-- Ordered field carrier (E3-S02)
------------------------------------------------------------------------

postulate
  ℝ        : Set
  0ℝ 1ℝ    : ℝ
  _+_ _*_  : ℝ → ℝ → ℝ
  _≤_      : ℝ → ℝ → Set

infix  4 _≤_
infixl 6 _+_
infixl 7 _*_

postulate
  ≤-refl   : ∀ {x}     → x ≤ x
  ≤-trans  : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
  +-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
  0≤1      : 0ℝ ≤ 1ℝ

------------------------------------------------------------------------
-- Supremum over the unit box (E3-S02): used to define brittleness β,
-- the worst-case constraint violation over the uncertainty set.
------------------------------------------------------------------------

postulate
  sup      : (ℝ → ℝ) → ℝ
  sup-mono : ∀ {f g} → (∀ x → f x ≤ g x) → sup f ≤ sup g

------------------------------------------------------------------------
-- Definite integral over [0,1] (E3-S03): the brittleness-normalized
-- integral of the violation CDF that defines hardness η.
------------------------------------------------------------------------

postulate
  ∫            : (ℝ → ℝ) → ℝ                               -- ∫₀¹ f
  ∫-mono       : ∀ {f g} → (∀ x → f x ≤ g x) → ∫ f ≤ ∫ g
  ∫-nonneg     : ∀ {f}   → (∀ x → 0ℝ ≤ f x) → 0ℝ ≤ ∫ f
  ∫-bounded-1  : ∀ {f}   → (∀ x → f x ≤ 1ℝ) → ∫ f ≤ 1ℝ
