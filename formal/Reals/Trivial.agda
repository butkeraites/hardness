{-# OPTIONS --safe #-}

-- A concrete instance of RealsWithIntegral (E3 spike, story E3-S01): the trivial
-- one-point model, carrier = ⊤. It witnesses that the interface is *inhabited*
-- (the record is consistent and downstream theorems instantiate against a real
-- value) and exercises the interface-first wiring end to end: see the use of
-- Hardness.Bounded below, the parameterised boundedness theorem applied to this
-- instance.
--
-- IMPORTANT — this is a consistency / instantiation witness, NOT the intended
-- reals. Because the carrier is ⊤, every order relation holds, sup/∫ are
-- constant, and every equation holds by refl (η-eta for the unit record). The
-- interface now carries the equational pinning laws from the spike finding
-- (∫-cong, ∫-add, ∫-const — recorded in ADR 0002 and POSTULATES.md), yet this
-- model STILL satisfies all of them, because on a one-point carrier every law
-- degenerates to tt ≡ tt. The remaining excluder is a non-triviality axiom
-- (0ℝ ≠ 1ℝ, or an apartness) plus the sup least-upper-bound laws; until those
-- land (E3-S02/S03), the interface continues to admit this degenerate model.

module Reals.Trivial where

open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (refl)
open import Reals.Interface

-- The one-point model: ⊤ with everything trivial. All laws hold because the
-- order ⊤ → ⊤ → ⊤ is total and degenerate.
trivialR : RealsWithIntegral
trivialR = record
  { orderedField = record
      { ℝ        = ⊤
      ; _≤_      = λ _ _ → ⊤
      ; 0ℝ       = tt
      ; 1ℝ       = tt
      ; _+_      = λ _ _ → tt
      ; _*_      = λ _ _ → tt
      ; ≤-refl   = tt
      ; ≤-trans  = λ _ _ → tt
      ; +-mono-≤ = λ _ _ → tt
      ; 0≤1      = tt
      }
  ; sup         = λ _ → tt
  ; sup-mono    = λ _ → tt
  ; ∫           = λ _ → tt
  ; ∫-mono      = λ _ → tt
  ; ∫-nonneg    = λ _ → tt
  ; ∫-bounded-1 = λ _ → tt
  ; ∫-cong      = λ _ → refl
  ; ∫-add       = refl
  ; ∫-const     = λ _ → refl
  }

-- End-to-end check that the abstract downstream theorems instantiate against a
-- concrete RealsWithIntegral. (`import Hardness.Bounded trivialR` already forces
-- Agda to accept trivialR as a valid instance; this also applies the theorems.)
open import Hardness.Bounded trivialR using (η-bounded)

boundedness-on-trivialR = η-bounded (λ _ → tt) tt (λ _ → tt) (λ _ → tt)

-- Same end-to-end witness for the mean-violation identity (paper Lemma 1,
-- complementarity form): mvi applied to trivialR with the constant-tt F, G.
open import Hardness.MeanViolation trivialR using (mvi)

mean-violation-on-trivialR = mvi (λ _ → tt) (λ _ → tt) tt (λ _ → refl)
