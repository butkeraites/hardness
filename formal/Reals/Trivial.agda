{-# OPTIONS --safe #-}

-- A concrete instance of RealsWithIntegral (E3 spike, story E3-S01): the trivial
-- one-point model, carrier = ⊤. It witnesses that the interface is *inhabited*
-- (the record is consistent and downstream theorems instantiate against a real
-- value) and exercises the interface-first wiring end to end: see the use of
-- Hardness.Bounded below, the parameterised boundedness theorem applied to this
-- instance.
--
-- IMPORTANT — this is a consistency / instantiation witness, NOT the intended
-- reals. Because the carrier is ⊤, every order relation holds and sup/∫ are
-- constant. That exposes the key SPIKE FINDING (recorded in ADR 0002 and
-- POSTULATES.md): the current sup/∫ laws are too weak to exclude such degenerate
-- models — a constant operator already satisfies ∫-mono/∫-nonneg/∫-bounded-1 and
-- sup-mono. Before the real agda-unimath / Bishop instance is built (E3-S02/S03),
-- the interface must gain pinning laws (e.g. ∫ of the constant 1 is 1, sup is a
-- least upper bound) and a non-triviality axiom (0ℝ ≠ 1ℝ) to rule this model out.

module Reals.Trivial where

open import Data.Unit using (⊤; tt)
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
  }

-- End-to-end check that the abstract downstream theorem instantiates against a
-- concrete RealsWithIntegral. (`import Hardness.Bounded trivialR` already forces
-- Agda to accept trivialR as a valid instance; this also applies the theorem.)
open import Hardness.Bounded trivialR using (η-bounded)

boundedness-on-trivialR = η-bounded (λ _ → tt) tt (λ _ → tt) (λ _ → tt)
