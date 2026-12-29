/-
# Definições do Hardness, no modelo concreto do artigo

Fonte: `docs/Study_of_hardness/main.tex`, seção `sec:measure`.

Uma restrição `a·x ≤ b` com `n` variáveis tem coeficientes `a_i ∈ [lo_i, hi_i]` e lado direito
`b ∈ [bLo, bHi]`, independentes e uniformes; largura zero é permitida (o termo fica parado num
ponto). Tudo é parametrizado pelo cubo `[0,1]^(n+1)` com a medida de Lebesgue:

* `u 0` sorteia o lado direito: `b = bLo + (bHi - bLo) * u 0`;
* `u i.succ` sorteia o coeficiente `i`: `a_i = lo_i + (hi_i - lo_i) * u i.succ`.

`lei_dados`, em `Hardness/Lei.lean`, prova que a lei de `(b, a)` assim obtida é o produto das leis
uniformes nos intervalos: a medida de referência do artigo restrita a UMA linha.
O artigo pede independência também entre linhas; essa lei conjunta não é construída aqui. A nota
ponderada não depende dela, porque só usa a lei de cada linha.
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory Set

namespace Hardness

/-- Lebesgue no cubo `[0,1]^k`: `k` números independentes e uniformes em `[0,1]`. -/
noncomputable def cubo (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc 0 1)

/-- Uma restrição `a·x ≤ b` com dados intervalares. -/
structure Restricao (n : ℕ) where
  /-- extremo inferior de cada coeficiente -/
  lo : Fin n → ℝ
  /-- extremo superior de cada coeficiente -/
  hi : Fin n → ℝ
  /-- extremo inferior do lado direito -/
  bLo : ℝ
  /-- extremo superior do lado direito -/
  bHi : ℝ
  lo_le_hi : ∀ i, lo i ≤ hi i
  bLo_le_bHi : bLo ≤ bHi

namespace Restricao

variable {n : ℕ} (c : Restricao n) (x : Fin n → ℝ)

/-- Coeficiente `i` sorteado pelo ponto `u` do cubo. -/
def coef (u : Fin (n + 1) → ℝ) (i : Fin n) : ℝ := c.lo i + (c.hi i - c.lo i) * u i.succ

/-- Lado direito sorteado pelo ponto `u` do cubo. -/
def rhs (u : Fin (n + 1) → ℝ) : ℝ := c.bLo + (c.bHi - c.bLo) * u 0

/-- Violação `Z = Σ a_i x_i - b` (`g_j`, `Z_j`). -/
def Z (u : Fin (n + 1) → ℝ) : ℝ := ∑ i, c.coef u i * x i - c.rhs u

/-- Pior caso da violação, `Σ hi_i x_i - bLo`. Para `x ≥ 0` é o supremo de fato, e atingido:
veja `isGreatest_supZ` e `isGreatest_supZ_caixa` em `Hardness/Basic.lean`. Com alguma entrada
negativa em `x` é só a extensão algébrica da fórmula, e pode ficar abaixo do supremo. -/
def supZ : ℝ := ∑ i, c.hi i * x i - c.bLo

/-- Brittleness `β = max(sup Z, 0)`. -/
noncomputable def beta : ℝ := max (c.supZ x) 0

/-- Violação média `E[Z⁺]`. -/
noncomputable def EZpos : ℝ := ∫ u, max (c.Z x u) 0 ∂cubo (n + 1)

/-- Chance de falha `p = P(Z > 0)`. -/
noncomputable def p : ℝ := (cubo (n + 1)).real {u | 0 < c.Z x u}

/-- Hardness de uma restrição: `1 - E[Z⁺]/β` se `β > 0`, e `1` se `β = 0`. -/
noncomputable def eta : ℝ := if 0 < c.beta x then 1 - c.EZpos x / c.beta x else 1

/-- Hardness na forma da definição original, `∫₀¹ P(Z ≤ α β) dα`.
`etaOrig_eq_eta` prova que coincide com `eta` para `x ≥ 0`. -/
noncomputable def etaOrig : ℝ :=
  ∫ α in (0 : ℝ)..1, (cubo (n + 1)).real {u | c.Z x u ≤ α * c.beta x}

end Restricao

/-- Pesos estritamente positivos de soma 1. -/
structure Pesos (m : ℕ) where
  peso : Fin m → ℝ
  pos : ∀ j, 0 < peso j
  soma : ∑ j, peso j = 1

/-- Hardness ponderada `η(x) = Σ_j p_j η_j(x)`. -/
noncomputable def etaPond {m n : ℕ} (w : Pesos m) (cs : Fin m → Restricao n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, w.peso j * (cs j).eta x

end Hardness
