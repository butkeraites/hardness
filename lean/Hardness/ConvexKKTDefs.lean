/-
# Vocabulário das condições de ótimo de `RC(τ)`

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Teorema `thm:opt-kkt`. Só
definições; os resultados estão em `ConvexKKT.lean`, e em `ConvexContra.lean` o que pode falhar com
hipóteses mais fracas.
-/
import Hardness.ConvexRC
import Hardness.Lei
import Hardness.Genuina

open MeasureTheory Set

namespace Hardness

namespace Restricao

variable {n : ℕ} (c : Restricao n) (x : Fin n → ℝ)

/-- Linha de exposição `E[a_i 1{Z(x) > 0}]`, a fórmula que o artigo dá para `∇φ`. -/
noncomputable def exposicao (i : Fin n) : ℝ := ∫ u in {u | 0 < c.Z x u}, c.coef u i ∂cubo (n + 1)

/-- `ψ_τ(x) = E[Z⁺] - (1-τ) sup Z`. -/
noncomputable def psi (τ : ℝ) : ℝ := c.EZpos x - (1 - τ) * c.supZ x

end Restricao

variable {k m n : ℕ}

/-- O poliedro `{x : A x ≤ d}`. -/
def poliedro (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ l, ∑ i, A l i * x i ≤ d l}

/-- `x` é ótimo de `RC(τ)`: viável e de menor custo `v·x`. -/
def Otimo (cs : Fin m → Restricao n) (X : Set (Fin n → ℝ)) (v : Fin n → ℝ) (τ : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ viavelRC cs X τ ∧ ∀ y ∈ viavelRC cs X τ, ∑ i, v i * x i ≤ ∑ i, v i * y i

/-- A qualificação, hipótese (a) do teorema: um `x̄ ∈ X` com, para cada `j`, `sup Z_j < 0` ou
`ψ_j < 0`. -/
def PontoEstrito (cs : Fin m → Restricao n) (X : Set (Fin n → ℝ)) (τ : Fin m → ℝ) : Prop :=
  ∃ y ∈ X, ∀ j, (cs j).supZ y < 0 ∨ (cs j).psi y (τ j) < 0

/-- Ótimo com a hipótese fraca de incerteza: `X = {A x ≤ d}` dentro do ortante, `τ ∈ [0,1)`, `x`
ótimo, ponto estrito em `X` e incerteza de verdade em `x` só nas restrições ativas, `η_j(x) = τ_j`.
O teorema pede mais, incerteza também onde `sup Z_j(x) = 0`; `ContraRC.kkt_falso` mostra por quê. -/
structure OtimoRegular (cs : Fin m → Restricao n) (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (v : Fin n → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) : Prop where
  ortante : ∀ y ∈ poliedro A d, ∀ i, 0 ≤ y i
  meta_mem : ∀ j, τ j ∈ Ico (0 : ℝ) 1
  otimo : Otimo cs (poliedro A d) v τ x
  estrito : PontoEstrito cs (poliedro A d) τ
  genuina : ∀ j, (cs j).eta x = τ j → (cs j).Genuina x

/-- Multiplicadores: `λ ≥ 0` só nas restrições ativas, `μ ≥ 0` só nas linhas
ativas de `X`, e `v = Σ_j λ_j [(1-τ_j) hi_j - E[a_j 1{Z_j > 0}]] - Aᵀ μ`. -/
structure Multiplicadores (cs : Fin m → Restricao n) (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (v : Fin n → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin k → ℝ) : Prop where
  lam_nonneg : ∀ j, 0 ≤ lam j
  lam_ativa : ∀ j, lam j ≠ 0 → (cs j).eta x = τ j
  mu_nonneg : ∀ l, 0 ≤ mu l
  mu_ativa : ∀ l, mu l ≠ 0 → ∑ i, A l i * x i = d l
  estacionaria : ∀ i, v i = ∑ j, lam j * ((1 - τ j) * (cs j).hi i - (cs j).exposicao x i)
    - ∑ l, mu l * A l i

end Hardness
