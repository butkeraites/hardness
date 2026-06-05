{-# OPTIONS --safe #-}

-- A *meaningful* (non-degenerate) instance of the algebraic layer
-- `OrderedField`, built from agda-stdlib's exact rationals ℚ (E3 spike,
-- story E3-S01 / E3-S02 order layer). This discharges the order/field fields of
-- the interface against a real provider — the rationals, with their genuine
-- (decidable, total) order and exact arithmetic — rather than a collapse model.
--
-- Contrast with `Reals.Trivial`: there the carrier is ⊥-like (one point) and the
-- order is degenerate; here ℝ = ℚ with 0ℚ ≢ 1ℚ and a real order, so the laws
-- carry actual content. Every field is an agda-stdlib lemma, so the module stays
-- `--safe` with no postulates.
--
-- ℚ is not complete and has no integration, so it provides the OrderedField layer
-- only, not the analytic `sup`/`∫` of `RealsWithIntegral`. Completing the instance
-- (a complete-reals provider + a constructed integral) is the remaining E3-S03
-- work tracked in ADR 0002.

module Reals.Rational where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; +-mono-≤; nonNegative⁻¹)
open import Reals.Interface using (OrderedField)

-- 0ℚ ≤ 1ℚ from the standard library's non-negativity of 1ℚ.
0≤1 : 0ℚ ≤ 1ℚ
0≤1 = nonNegative⁻¹ 1ℚ

-- The rationals as a concrete ordered field. Order/field laws are stdlib lemmas.
ratOF : OrderedField
ratOF = record
  { ℝ        = ℚ
  ; _≤_      = _≤_
  ; 0ℝ       = 0ℚ
  ; 1ℝ       = 1ℚ
  ; _+_      = _+_
  ; _*_      = _*_
  ; ≤-refl   = ≤-refl
  ; ≤-trans  = ≤-trans
  ; +-mono-≤ = +-mono-≤
  ; 0≤1      = 0≤1
  }
