{-# OPTIONS --safe #-}

-- Toolchain smoke test (backlog E3-S01).
-- A green `agda --safe` build of this module is the audit artifact that the
-- Agda + standard-library toolchain is correctly stood up in CI. It proves
-- nothing about hardness yet; it only confirms the build gate works.

module Smoke where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

-- Definitional equality check.
2+2≡4 : 2 + 2 ≡ 4
2+2≡4 = refl

-- A one-step inductive proof, to confirm pattern matching + stdlib resolve.
+-identityʳ : (n : ℕ) → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)
