{-# OPTIONS --safe #-}

-- Second downstream theorem against the abstract reals interface: the
-- mechanizable *complementarity half* of paper Lemma 1, the mean-violation
-- identity η_j = 1 − E[Z_j⁺]/β_j (proofs/02-recovery.md / 07-aggregated.md).
--
-- Statement mechanized here: if F and G are pointwise complementary
-- (F t + G t ≡ 1 for every t), then their brittleness-normalised integrals
-- sum to 1: η F β + M F G β ≡ 1. With F the violation CDF and G = 1 − F its
-- survival function, M F G β is the normalised expected violation E[Z⁺]/β,
-- so this is exactly η = 1 − E[Z⁺]/β stated without subtraction (the
-- interface's OrderedField has no negation; complementarity form avoids it).
--
-- What is NOT mechanized: the identification of G with the normalized
-- expected-violation integrand — i.e. that ∫₀¹ (1 − F(αβ)) dα equals
-- E[Z⁺]/β. That is the Fubini/layer-cake step of proofs/02-recovery.md; it
-- needs measure theory beyond this interface and remains a numerical check
-- in docs/Study_of_hardness/proofs/check_proofs.py (gated by
-- tests/test_proofs.py).
--
-- Like Hardness.Bounded, the module is parameterised by a RealsWithIntegral
-- and uses only its integral laws (∫-add, ∫-cong, ∫-const), so it contains
-- ZERO postulates and is valid for every concrete instance.

open import Reals.Interface

module Hardness.MeanViolation (R : RealsWithIntegral) where

open RealsWithIntegral R

open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)

-- η F β = ∫₀¹ F(α · β) dα — the same definition Hardness.Bounded uses.
η : (ℝ → ℝ) → ℝ → ℝ
η F β = ∫ (λ α → F (α * β))

-- M F G β = ∫₀¹ G(α · β) dα — the brittleness-normalised integral of the
-- complement G of F. For G = 1 − F this is the normalised mean violation
-- E[Z⁺]/β of the closed-form engine (hardness_fechado.py: E_Zplus / beta).
M : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ
M F G β = ∫ (λ α → G (α * β))

-- Mean-violation identity, complementarity form: η F β + M F G β ≡ 1.
-- Proof: undo additivity, rewrite the integrand pointwise by the
-- complementarity hypothesis, integrate the constant 1.
mvi : (F G : ℝ → ℝ) (β : ℝ)
    → ((t : ℝ) → F t + G t ≡ 1ℝ)
    → η F β + M F G β ≡ 1ℝ
mvi F G β compl =
  trans (sym (∫-add {f = λ α → F (α * β)} {g = λ α → G (α * β)}))
        (trans (∫-cong (λ α → compl (α * β)))
               (∫-const 1ℝ))
