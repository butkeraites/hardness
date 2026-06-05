{-# OPTIONS --safe #-}

-- First downstream theorem against the abstract reals interface (E3 spike, story
-- E3-S01). It is the abstract skeleton of the boundedness property η(x) ∈ [0,1]
-- (paper Proposition 1 / proofs/01-boundedness.md / planned full story E3-S09):
-- the brittleness-normalised integral of a [0,1]-valued function lies in [0,1].
--
-- The module is *parameterised* by a RealsWithIntegral and uses only its
-- integral laws, so it contains ZERO postulates and is valid for every concrete
-- instance. It becomes "fully formalised" once applied to a real reals
-- development (ADR 0002); see Reals.Trivial for the first (degenerate) instance.

open import Reals.Interface

module Hardness.Bounded (R : RealsWithIntegral) where

open RealsWithIntegral R

open import Data.Product using (_×_; _,_)

-- η_j(x) = ∫₀¹ F(α · β) dα, the brittleness-normalised integral of the
-- violation CDF F at scale β (cf. the mean-violation form in §Block C).
η : (ℝ → ℝ) → ℝ → ℝ
η F β = ∫ (λ α → F (α * β))

-- Boundedness: if the CDF F is valued in [0,1] then so is η F β, for every β.
-- The proof is exactly the integral's nonnegativity and unit-bound laws applied
-- pointwise through the argument α ↦ α · β.
η-bounded : (F : ℝ → ℝ) (β : ℝ)
          → (∀ t → 0ℝ ≤ F t) → (∀ t → F t ≤ 1ℝ)
          → (0ℝ ≤ η F β) × (η F β ≤ 1ℝ)
η-bounded F β 0≤F F≤1 =
  ∫-nonneg (λ α → 0≤F (α * β)) , ∫-bounded-1 (λ α → F≤1 (α * β))
