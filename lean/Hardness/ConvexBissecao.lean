/-
# Bisseção para a nota mínima máxima

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Teorema
"Maximin hardness by bisection". O oráculo é exato e é uma hipótese: dado `τ`, devolve um
plano de `X` com todas as notas ao menos `τ`, ou `none` se não existe. O custo de cada chamada, e a
questão de cortes darem ou não tal oráculo em tempo finito, ficam fora.
-/
import Hardness.ConvexExemplos
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Set

namespace Hardness

variable {m n : ℕ} (cs : Fin m → Restricao n) (X : Set (Fin n → ℝ))

/-- Oráculo exato de viabilidade: responde com testemunha, e `none` só quando não há nenhuma. -/
structure Oraculo where
  resposta : ℝ → Option (Fin n → ℝ)
  certo : ∀ t x, resposta t = some x → x ∈ viavelRC cs X fun _ => t
  completo : ∀ t, resposta t = none → viavelRC cs X (fun _ => t) = ∅

/-- Oráculo exato sempre existe como função (sem dizer nada sobre calculá-lo). -/
noncomputable def Oraculo.classico : Oraculo cs X := by
  classical
  exact {
    resposta := fun t => if h : (viavelRC cs X fun _ => t).Nonempty then some h.some else none
    certo := fun t x hx => by
      by_cases h : (viavelRC cs X fun _ => t).Nonempty
      · rw [dite_eq_left h, Option.some.injEq] at hx
        exact hx ▸ h.some_mem
      · rw [dite_eq_right h] at hx; exact absurd hx (by simp)
    completo := fun t ht => by
      by_contra h
      rw [dite_eq_left (ne_empty_iff_nonempty.1 h)] at ht
      exact absurd ht (by simp) }

namespace Bissecao

/-- Estado: intervalo, melhor plano e número de chamadas já feitas ao oráculo. -/
structure Estado (n : ℕ) where
  lo : ℝ
  hi : ℝ
  plano : Fin n → ℝ
  chamadas : ℕ

variable {cs X}

/-- Um passo: uma chamada ao oráculo, no meio do intervalo. -/
noncomputable def passo (O : Oraculo cs X) (e : Estado n) : Estado n :=
  match O.resposta ((e.lo + e.hi) / 2) with
  | some x => ⟨(e.lo + e.hi) / 2, e.hi, x, e.chamadas + 1⟩
  | none => ⟨e.lo, (e.lo + e.hi) / 2, e.plano, e.chamadas + 1⟩

/-- `k` passos a partir de `[0,1]` e de um plano qualquer `x₀ ∈ X`. -/
noncomputable def roda (O : Oraculo cs X) (x₀ : Fin n → ℝ) : ℕ → Estado n
  | 0 => ⟨0, 1, x₀, 0⟩
  | k + 1 => passo O (roda O x₀ k)

theorem chamadas_roda (O : Oraculo cs X) (x₀ : Fin n → ℝ) (k : ℕ) : (roda O x₀ k).chamadas = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [roda, passo]
    split <;> simp [ih]

theorem largura_roda (O : Oraculo cs X) (x₀ : Fin n → ℝ) (k : ℕ) :
    (roda O x₀ k).hi - (roda O x₀ k).lo = (1 / 2) ^ k := by
  induction k with
  | zero => simp [roda]
  | succ k ih =>
    rw [roda, passo, pow_succ, ← ih]
    split <;> ring

/-- Invariante: o plano guardado está em `X` e cumpre `lo`; nenhum plano de `X` passa de `hi`. -/
theorem invariante [Nonempty (Fin m)] (O : Oraculo cs X) (h0 : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ X) (k : ℕ) :
    (roda O x₀ k).plano ∈ X ∧ (roda O x₀ k).lo ≤ ⨅ j, (cs j).eta (roda O x₀ k).plano ∧
      ∀ y ∈ X, ⨅ j, (cs j).eta y ≤ (roda O x₀ k).hi := by
  have hbd : ∀ y, BddBelow (range fun j => (cs j).eta y) := fun y => (finite_range _).bddBelow
  induction k with
  | zero =>
    refine ⟨hx₀, le_ciInf fun j => ((cs j).eta_mem_Icc (h0 _ hx₀)).1, fun y hy => ?_⟩
    exact (ciInf_le (hbd y) (Classical.arbitrary _)).trans ((cs _).eta_mem_Icc (h0 y hy)).2
  | succ k ih =>
    rw [roda, passo]
    split
    · next x hx =>
      have h := O.certo _ _ hx
      exact ⟨h.1, le_ciInf h.2.2, ih.2.2⟩
    · next hx =>
      refine ⟨ih.1, ih.2.1, fun y hy => ?_⟩
      by_contra hc
      have : y ∈ viavelRC cs X fun _ => ((roda O x₀ k).lo + (roda O x₀ k).hi) / 2 :=
        ⟨hy, h0 y hy, fun j => (not_le.1 hc).le.trans (ciInf_le (hbd y) j)⟩
      rw [O.completo _ hx] at this
      exact this

/-- **Bisseção**. Com um oráculo exato e um plano inicial `x₀ ∈ X`, depois de `k = ⌈log₂(1/ε)⌉₊`
chamadas (teto em `ℕ`: zero quando `ε ≥ 1`; contadas no estado), o intervalo tem largura no máximo
`ε` e contém `τ* = sup_{x ∈ X} min_j η_j(x)`, e o plano guardado está em `X` e tem nota mínima ao
menos `τ* - ε`. Vale para todo `ε > 0`, e `X` só precisa estar no ortante: não uso compacidade nem
convexidade. Com `X` compacto, `τ*` é atingido (`maximin_atingido`). -/
theorem bissecao [Nonempty (Fin m)] (O : Oraculo cs X) (h0 : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ X) {ε : ℝ} (hε : 0 < ε) :
    let e := roda O x₀ ⌈Real.logb 2 (1 / ε)⌉₊
    let T := ⨆ x : X, ⨅ j, (cs j).eta x
    e.chamadas = ⌈Real.logb 2 (1 / ε)⌉₊ ∧ e.hi - e.lo ≤ ε ∧ T ∈ Icc e.lo e.hi ∧ e.plano ∈ X ∧
      T - ε ≤ ⨅ j, (cs j).eta e.plano := by
  intro e T
  obtain ⟨h1, h2, h3⟩ := invariante O h0 hx₀ ⌈Real.logb 2 (1 / ε)⌉₊
  have hw : e.hi - e.lo ≤ ε := by
    rw [largura_roda, one_div, inv_pow, inv_le_comm₀ (by positivity) hε, ← one_div,
      ← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact Nat.le_ceil _
  have hne : Nonempty X := ⟨⟨x₀, hx₀⟩⟩
  have hT1 : T ≤ e.hi := ciSup_le fun y : X => h3 y y.2
  have hT0 : ⨅ j, (cs j).eta e.plano ≤ T :=
    le_ciSup (f := fun x : X => ⨅ j, (cs j).eta x)
      ⟨e.hi, by rintro _ ⟨y, rfl⟩; exact h3 y y.2⟩ ⟨e.plano, h1⟩
  exact ⟨chamadas_roda _ _ _, hw, ⟨h2.trans hT0, hT1⟩, h1, by linarith⟩

end Bissecao

/-- Para `ε = 1/1000` são 10 chamadas. -/
theorem dez_chamadas : ⌈Real.logb 2 (1 / (1 / 1000 : ℝ))⌉₊ = 10 := by
  rw [one_div_one_div, Nat.ceil_eq_iff (by norm_num)]
  constructor
  · rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
    have : ((10 : ℕ) : ℝ) - 1 = ((9 : ℕ) : ℝ) := by norm_num
    norm_num
  · rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num), Real.rpow_natCast]
    norm_num

open ExemploMedia ExemploOtimo Bissecao in
/-- **Exemplo**: `Z₁ = x - U`, `Z₂ = 2 - x - V`, `X = [0,2]`, onde o máximo da nota mínima é `1/4`
(`maximin_exemplo`). Com qualquer oráculo exato, e começando em `x = 0`, 10 chamadas dão um plano
com nota mínima ao menos `1/4 - 1/1000`. -/
theorem bissecao_exemplo (O : Oraculo cs₁ (Icc ![(0 : ℝ)] ![2])) :
    (roda O ![0] 10).chamadas = 10 ∧
      1 / 4 - 1 / 1000 ≤ ⨅ j, (cs₁ j).eta (roda O ![0] 10).plano := by
  have h := bissecao O (fun x hx i => by
    have := hx.1 i
    rw [Subsingleton.elim i 0] at this ⊢
    simpa using this) (x₀ := ![0]) ⟨le_rfl, fun i => by simp⟩ (ε := 1 / 1000) (by norm_num)
  rw [dez_chamadas] at h
  refine ⟨h.1, le_trans (sub_le_sub_right ?_ _) h.2.2.2.2⟩
  rw [← maximin_exemplo.2]
  exact le_ciSup (f := fun x : Icc ![(0 : ℝ)] ![2] => ⨅ j, (cs₁ j).eta x)
    ⟨1 / 4, by rintro _ ⟨y, rfl⟩; exact maximin_exemplo.1 y y.2⟩
    ⟨![1], fun i => by simp, fun i => by simp⟩

end Hardness
