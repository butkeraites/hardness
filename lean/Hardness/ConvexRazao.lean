/-
# Maximizar a nota agregada: a transformação de Charnes-Cooper

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Teorema
"Single-ratio maximization is convex after transformation". O mínimo transformado pode não
existir (`minimo_pode_faltar`), e uma solução com `t = 0` não prova que o máximo não é atingido
(`t_zero_nao_prova_nada`). O que vale é a igualdade dos ínfimos
(`inf_transformado`) e `atinge_iff`: há plano ótimo se e só se há solução transformada com `t > 0`.
A forma com uma restrição só é o caso `m = 1`. O método de Dinkelbach e a
"criticality-ratio law", que o artigo traz em observações, não estão aqui.
-/
import Hardness.ConvexMedia

open MeasureTheory Set Filter Topology

namespace Hardness

namespace Razao

variable {m n : ℕ} (cs : Fin m → Restricao n) (X : Set (Fin n → ℝ))

/-- Nota agregada `1 - Σ E[Z_j⁺] / Σ β_j`, e `1` se `Σ β_j = 0`. -/
noncomputable def etaAgr (x : Fin n → ℝ) : ℝ :=
  if 0 < ∑ j, (cs j).beta x then 1 - (∑ j, (cs j).EZpos x) / ∑ j, (cs j).beta x else 1

/-- A faixa exposta `X°⁺`: `x ∈ X`, todo `sup Z_j ≥ 0` e soma positiva. -/
def faixa : Set (Fin n → ℝ) := {x ∈ X | (∀ j, 0 ≤ (cs j).supZ x) ∧ 0 < ∑ j, (cs j).supZ x}

/-- A razão `Σ E[Z_j⁺] / Σ sup Z_j`. -/
noncomputable def razao (x : Fin n → ℝ) : ℝ := (∑ j, (cs j).EZpos x) / ∑ j, (cs j).supZ x

variable {cs X}

/-- Na faixa, a nota agregada é `1 - razão`. -/
theorem etaAgr_eq {x : Fin n → ℝ} (hx : x ∈ faixa cs X) : etaAgr cs x = 1 - razao cs x := by
  have : ∑ j, (cs j).beta x = ∑ j, (cs j).supZ x :=
    Finset.sum_congr rfl fun j _ => max_eq_left (hx.2.1 j)
  rw [etaAgr, this, ite_eq_left hx.2.2, razao]

variable (cs X)

/-- `a·y - t b` nos dados sorteados por `u`. -/
def Zh (c : Restricao n) (q : (Fin n → ℝ) × ℝ) (u : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, c.coef u i * q.1 i - q.2 * c.rhs u

/-- Objetivo transformado, `Σ_j E[(a_j·y - t b_j)⁺]`. -/
noncomputable def num (q : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ j, ∫ u, max (Zh (cs j) q u) 0 ∂cubo (n + 1)

/-- Normalização, `Σ_j (hi_j·y - bLo_j t)`. -/
def den (q : (Fin n → ℝ) × ℝ) : ℝ := ∑ j, (∑ i, (cs j).hi i * q.1 i - q.2 * (cs j).bLo)

/-- `cone(X°⁺) = {(y, t) : t > 0, y/t ∈ X°⁺}`. -/
def cone : Set ((Fin n → ℝ) × ℝ) := {q | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ faixa cs X}

/-- Conjunto viável transformado: fecho do cone, com a normalização igual a 1. -/
def viavelT : Set ((Fin n → ℝ) × ℝ) := {q ∈ closure (cone cs X) | den cs q = 1}

/-! ## Objetivo convexo e contínuo -/

theorem continuous_Zh (c : Restricao n) (q : (Fin n → ℝ) × ℝ) : Continuous (Zh c q) := by
  unfold Zh Restricao.coef Restricao.rhs; fun_prop

theorem Zh_comb (c : Restricao n) (p q : (Fin n → ℝ) × ℝ) (a b : ℝ) (u) :
    Zh c (a • p + b • q) u = a * Zh c p u + b * Zh c q u := by
  have : ∑ i, c.coef u i * (a • p + b • q).1 i
      = a * ∑ i, c.coef u i * p.1 i + b * ∑ i, c.coef u i * q.1 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold Zh
  rw [this]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

theorem integravel_Zh (c : Restricao n) (q) :
    Integrable (fun u => max (Zh c q u) 0) (cubo (n + 1)) :=
  integravel_cubo ((continuous_Zh c q).max continuous_const)

/-- **O objetivo transformado é convexo** em todo o espaço `(y, t)`. -/
theorem convexOn_num : ConvexOn ℝ univ (num cs) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb _ => ?_⟩
  simp only [num, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integravel_Zh (cs j) p).const_mul a) ((integravel_Zh (cs j) q).const_mul b)]
  refine integral_mono (integravel_Zh (cs j) _)
    (((integravel_Zh (cs j) p).const_mul a).add ((integravel_Zh (cs j) q).const_mul b)) fun u => ?_
  simp only [Zh_comb]
  refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) ?_
  exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

theorem continuous_num : Continuous (num cs) :=
  continuousOn_univ.1 ((convexOn_num cs).continuousOn isOpen_univ)

theorem continuous_den : Continuous (den cs) := by unfold den; fun_prop

theorem den_comb (p q : (Fin n → ℝ) × ℝ) (a b : ℝ) :
    den cs (a • p + b • q) = a * den cs p + b * den cs q := by
  simp only [den, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∑ i, (cs j).hi i * (a • p + b • q).1 i
      = a * ∑ i, (cs j).hi i * p.1 i + b * ∑ i, (cs j).hi i * q.1 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

/-- Homogeneidade: em `(t x, t)` o objetivo é `t Σ E[Z_j(x)⁺]`. -/
theorem num_escala {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) :
    num cs (t • x, t) = t * ∑ j, (cs j).EZpos x := by
  simp only [num, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Restricao.EZpos, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have : Zh (cs j) (t • x, t) u = t * (cs j).Z x u := by
    simp only [Zh, Restricao.Z, mul_sub, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this, mul_max_of_nonneg _ _ ht, mul_zero]

theorem den_escala (t : ℝ) (x : Fin n → ℝ) : den cs (t • x, t) = t * ∑ j, (cs j).supZ x := by
  simp only [den, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Restricao.supZ, mul_sub, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Todo ponto com `t > 0` tem a forma `(t x, t)`, com `x = y/t`. -/
theorem forma {q : (Fin n → ℝ) × ℝ} (ht : 0 < q.2) : q = (q.2 • (q.2⁻¹ • q.1), q.2) := by
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

variable {X}

/-- **O conjunto viável transformado é convexo** se `X` é convexo. -/
theorem convex_viavelT (hX : Convex ℝ X) : Convex ℝ (viavelT cs X) := by
  have hf : Convex ℝ (faixa cs X) := by
    intro x hx y hy a b ha hb hab
    have h1 : ∀ j, (cs j).supZ (a • x + b • y) = a * (cs j).supZ x + b * (cs j).supZ y :=
      fun j => (cs j).supZ_comb x y hab
    refine ⟨hX hx.1 hy.1 ha hb hab, fun j => ?_, ?_⟩
    · rw [h1]; exact add_nonneg (mul_nonneg ha (hx.2.1 j)) (mul_nonneg hb (hy.2.1 j))
    · simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases ha.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx.2.2) (mul_nonneg hb hy.2.2.le)
      · have : b = 1 := by linarith
        rw [← h, this]; linarith [hy.2.2]
  have hc : Convex ℝ (cone cs X) := by
    intro p hp q hq a b ha hb hab
    have hT : 0 < a * p.2 + b * q.2 := by
      rcases ha.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hp.1) (mul_nonneg hb hq.1.le)
      · have : b = 1 := by linarith
        rw [← h, this]; linarith [hq.1]
    refine ⟨hT, ?_⟩
    have h1 := hf hp.2 hq.2 (div_nonneg (mul_nonneg ha hp.1.le) hT.le)
      (div_nonneg (mul_nonneg hb hq.1.le) hT.le) (by rw [← add_div, div_self hT.ne'])
    convert h1 using 1
    ext i
    have h2 := hp.1.ne'
    have h3 := hq.1.ne'
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp
  intro p hp q hq a b ha hb hab
  exact ⟨hc.closure hp.1 hq.1 ha hb hab, by rw [den_comb, hp.2, hq.2]; linarith⟩

/-! ## A equivalência -/

/-- Um plano da faixa vira um ponto viável com `t > 0` e objetivo igual à razão. -/
theorem leva {x : Fin n → ℝ} (hx : x ∈ faixa cs X) :
    ((∑ j, (cs j).supZ x)⁻¹ • x, (∑ j, (cs j).supZ x)⁻¹) ∈ viavelT cs X ∧
      num cs ((∑ j, (cs j).supZ x)⁻¹ • x, (∑ j, (cs j).supZ x)⁻¹) = razao cs x := by
  have h := inv_pos.2 hx.2.2
  refine ⟨⟨subset_closure ⟨h, ?_⟩, ?_⟩, ?_⟩
  · simp only
    rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    exact hx
  · rw [den_escala, inv_mul_cancel₀ hx.2.2.ne']
  · rw [num_escala _ h.le, razao, div_eq_inv_mul]

/-- Uma cota inferior da razão na faixa vale para o objetivo em todo ponto viável, mesmo com
`t = 0`. -/
theorem cota_passa {r : ℝ} (hr : ∀ x ∈ faixa cs X, r ≤ razao cs x) :
    ∀ q ∈ viavelT cs X, r ≤ num cs q := by
  have h : closure (cone cs X) ⊆ {q | r * den cs q ≤ num cs q} := by
    refine closure_minimal (fun q hq => ?_)
      (isClosed_le (continuous_const.mul (continuous_den cs)) (continuous_num cs))
    have h1 := hr _ hq.2
    rw [razao, le_div_iff₀ hq.2.2.2] at h1
    rw [mem_ofPred_eq, forma hq.1, den_escala, num_escala _ hq.1.le]
    have := mul_le_mul_of_nonneg_left h1 hq.1.le
    linarith
  intro q hq
  have h2 := h hq.1
  rw [mem_ofPred_eq, hq.2, mul_one] at h2
  exact h2

/-- **Os ínfimos coincidem** (parte (i)): o ínfimo do objetivo
transformado é o ínfimo de `Σ E[Z_j⁺]/Σ sup Z_j` na faixa. Não pede nada de `X`. Para faixa vazia os
dois lados são `0` por convenção da mathlib; o caso com conteúdo é o de faixa não vazia. -/
theorem inf_transformado : sInf (num cs '' viavelT cs X) = sInf (razao cs '' faixa cs X) := by
  have hb : BddBelow (razao cs '' faixa cs X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun j _ => (cs j).EZpos_nonneg x) hx.2.2.le
  have hle : ∀ q ∈ viavelT cs X, sInf (razao cs '' faixa cs X) ≤ num cs q :=
    cota_passa cs fun x hx => csInf_le hb ⟨x, hx, rfl⟩
  rcases (faixa cs X).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · have h1 : cone cs X = ∅ := by
      ext q; simp [cone, he]
    simp [viavelT, h1, he]
  · refine le_antisymm (le_csInf ⟨_, x, hx, rfl⟩ ?_) (le_csInf ⟨_, _, (leva cs hx).1, rfl⟩ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      rw [← (leva cs hy).2]
      exact csInf_le ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact hle q hq⟩ ⟨_, (leva cs hy).1, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hle q hq

/-- **Volta**: um ponto viável com `t > 0` dá o plano `y/t` na faixa, com a mesma razão. Pede
`X` fechado, o que vale para poliedro. -/
theorem volta (hX : IsClosed X) {q : (Fin n → ℝ) × ℝ} (hq : q ∈ viavelT cs X) (ht : 0 < q.2) :
    q.2⁻¹ • q.1 ∈ faixa cs X ∧ razao cs (q.2⁻¹ • q.1) = num cs q := by
  have hcl : IsClosed {x | x ∈ X ∧ ∀ j, 0 ≤ (cs j).supZ x} := by
    simp only [ofPred_and, ofPred_forall, ofPred_mem_eq]
    exact hX.inter (isClosed_iInter fun j => isClosed_le continuous_const (cs j).continuous_supZ)
  have hc : ContinuousAt (fun q : (Fin n → ℝ) × ℝ => q.2⁻¹ • q.1) q :=
    (continuousAt_snd.inv₀ ht.ne').smul continuousAt_fst
  have h1 : q.2⁻¹ • q.1 ∈ {x | x ∈ X ∧ ∀ j, 0 ≤ (cs j).supZ x} :=
    closure_minimal (show faixa cs X ⊆ {x | x ∈ X ∧ ∀ j, 0 ≤ (cs j).supZ x} from
      fun x hx => ⟨hx.1, hx.2.1⟩) hcl
      (hc.continuousWithinAt.mem_closure hq.1 fun p hp => hp.2)
  have hd := hq.2
  rw [forma ht, den_escala] at hd
  have hs : 0 < ∑ j, (cs j).supZ (q.2⁻¹ • q.1) := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.1 hc)
    linarith
  refine ⟨⟨h1.1, h1.2, hs⟩, ?_⟩
  have hn : num cs q = q.2 * ∑ j, (cs j).EZpos (q.2⁻¹ • q.1) := by
    conv_lhs => rw [forma ht]
    exact num_escala cs ht.le _
  rw [razao, hn, div_eq_iff hs.ne']
  calc _ = (∑ j, (cs j).EZpos (q.2⁻¹ • q.1)) * 1 := (mul_one _).symm
    _ = _ := by rw [← hd]; ring

/-- **Há plano ótimo se e só se há solução transformada com `t > 0`** (parte (iii)). "Plano
ótimo" é um máximo de `η_agr` na faixa `X°⁺`; "solução" é um ponto viável que minimiza o objetivo
transformado entre todos os viáveis, inclusive os com `t = 0`. Pede só `X` fechado. -/
theorem atinge_iff (hX : IsClosed X) :
    (∃ x ∈ faixa cs X, ∀ y ∈ faixa cs X, etaAgr cs y ≤ etaAgr cs x) ↔
      ∃ q ∈ viavelT cs X, 0 < q.2 ∧ ∀ p ∈ viavelT cs X, num cs q ≤ num cs p := by
  constructor
  · rintro ⟨x, hx, hmax⟩
    refine ⟨_, (leva cs hx).1, inv_pos.2 hx.2.2, fun p hp => ?_⟩
    rw [(leva cs hx).2]
    refine cota_passa cs (fun y hy => ?_) p hp
    have := hmax y hy
    rw [etaAgr_eq hx, etaAgr_eq hy] at this
    linarith
  · rintro ⟨q, hq, ht, hmin⟩
    obtain ⟨h1, h2⟩ := volta cs hX hq ht
    refine ⟨_, h1, fun y hy => ?_⟩
    rw [etaAgr_eq h1, etaAgr_eq hy, h2, ← (leva cs hy).2]
    linarith [hmin _ (leva cs hy).1]

/-- **Faixa compacta e não vazia: o máximo é atingido**. Sem "não vazia" é falso. -/
theorem atinge_de_compacta (hK : IsCompact (faixa cs X)) (hne : (faixa cs X).Nonempty) :
    ∃ x ∈ faixa cs X, ∀ y ∈ faixa cs X, etaAgr cs y ≤ etaAgr cs x := by
  have hc : ContinuousOn (razao cs) (faixa cs X) := by
    have k1 : Continuous fun x => ∑ j, (cs j).EZpos x := by fun_prop
    have k2 : Continuous fun x => ∑ j, (cs j).supZ x := by fun_prop
    exact k1.continuousOn.div k2.continuousOn fun x hx => hx.2.2.ne'
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [etaAgr_eq hx, etaAgr_eq hy]
  linarith [isMinOn_iff.1 hmin y hy]

end Razao

/-! ## Contraexemplos -/

namespace RazaoContra

open Razao ExemploMedia

/-- `X = {x ≥ 1}`. -/
def X : Set (Fin 1 → ℝ) := {x | 1 ≤ x 0}

theorem X_fechado : IsClosed X := isClosed_le continuous_const (continuous_apply 0)

theorem um_var (x : Fin 1 → ℝ) : x = ![x 0] := by ext i; fin_cases i; rfl

/-- `Z = x U`, `U` uniforme em `[0,1]`. -/
def c₁ : Fin 1 → Restricao 1 := fun _ => linha 0 1 0 0 zero_le_one le_rfl

theorem razao_c₁ {t : ℝ} (ht : 0 < t) : razao c₁ ![t] = 1 / 2 := by
  simp only [razao, Fin.sum_univ_one, c₁]
  rw [Restricao.EZpos_de_falha_certa _ (by simpa using ht.le) (by simp [linha])]
  simp [linha, Restricao.supZ]
  field_simp

theorem faixa_c₁ (x : Fin 1 → ℝ) : x ∈ faixa c₁ X ↔ 1 ≤ x 0 := by
  constructor
  · exact fun h => h.1
  · intro h
    have : (0 : ℝ) < x 0 := by linarith
    exact ⟨h, fun _ => by simpa [c₁, linha, Restricao.supZ] using this.le,
      by simpa [c₁, linha, Restricao.supZ] using this⟩

/-- **Solução com `t = 0` não prova que o máximo não é atingido** (parte (iv)): com `Z = xU` e
`x ≥ 1`, `(y, t) = (1, 0)` é solução do problema transformado, e o máximo da nota é atingido em
`x = 1` (e em todo `x ≥ 1`). -/
theorem t_zero_nao_prova_nada :
    ((![1], 0) ∈ viavelT c₁ X ∧ ∀ p ∈ viavelT c₁ X, num c₁ (![1], 0) ≤ num c₁ p) ∧
      ∃ x ∈ faixa c₁ X, ∀ y ∈ faixa c₁ X, etaAgr c₁ y ≤ etaAgr c₁ x := by
  have hr : ∀ x ∈ faixa c₁ X, razao c₁ x = 1 / 2 := fun x hx => by
    have := (faixa_c₁ x).1 hx
    rw [um_var x]; exact razao_c₁ (by linarith)
  have hn : num c₁ (![1], 0) = 1 / 2 := by
    have h1 : ∀ u, Zh (c₁ 0) (![1], 0) u = (c₁ 0).Z ![1] u := fun u => by
      simp [Zh, Restricao.Z, Restricao.rhs, c₁, linha]
    simp only [num, Fin.sum_univ_one, h1]
    have h2 := razao_c₁ one_pos
    simp only [razao, Fin.sum_univ_one] at h2
    have h3 : (c₁ 0).supZ ![1] = 1 := by simp [c₁, linha, Restricao.supZ]
    rw [h3, div_one] at h2
    exact h2
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨![1], (faixa_c₁ _).2 (by simp), fun y hy => ?_⟩⟩
  · refine mem_closure_of_tendsto (b := atTop)
      (f := fun k : ℕ => ((![1], 1 / ((k : ℝ) + 1)) : (Fin 1 → ℝ) × ℝ))
      (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun k => ⟨by positivity, (faixa_c₁ _).2 ?_⟩)
    simp
  · simp [den, c₁, linha]
  · rw [hn]
    exact cota_passa c₁ fun x hx => (hr x hx).ge
  · rw [etaAgr_eq hy, etaAgr_eq ((faixa_c₁ _).2 (by simp)), hr y hy,
      hr _ ((faixa_c₁ _).2 (by simp))]

/-- `Z = 1 - x U`. -/
def c₂ : Fin 1 → Restricao 1 := fun _ => linha (-1) 0 (-1) (-1) (by norm_num) le_rfl

theorem EZpos_c₂ {t : ℝ} (ht : 1 ≤ t) : (c₂ 0).EZpos ![t] = 1 / (2 * t) := by
  have h0 : 0 < t := by linarith
  have hc : Continuous fun s : ℝ => max (1 - t + t * s) 0 := by fun_prop
  have hZ : ∀ u : Fin 2 → ℝ, (c₂ 0).Z ![t] u = 1 - t + t * u 1 := fun u => by
    simp [c₂, linha, Restricao.Z, Restricao.coef, Restricao.rhs]; ring
  have h1 : (c₂ 0).EZpos ![t] = ∫ s in (0 : ℝ)..1, max (1 - t + t * s) 0 := by
    simp only [Restricao.EZpos, hZ]
    rw [integral_coord (k := 2) 1 (f := fun s => max (1 - t + t * s) 0) (by fun_prop),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hb0 : 0 ≤ (t - 1) / t := div_nonneg (by linarith) h0.le
  have hb1 : (t - 1) / t ≤ 1 := (div_le_one h0).2 (by linarith)
  have hyb : t * ((t - 1) / t) = t - 1 := by field_simp
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := (t - 1) / t)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
    intervalIntegral.integral_congr (a := (t - 1) / t) (g := fun s => 1 - t + t * s)
      (fun s hs => ?_),
    intervalIntegral.integral_const,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · simp only [smul_eq_mul]
    field_simp
    ring
  · rw [uIcc_of_le hb1] at hs
    have := mul_le_mul_of_nonneg_left hs.1 h0.le
    exact max_eq_left (by linarith)
  · rw [uIcc_of_le hb0] at hs
    have := mul_le_mul_of_nonneg_left hs.2 h0.le
    exact max_eq_right (by linarith)

theorem faixa_c₂ (x : Fin 1 → ℝ) : x ∈ faixa c₂ X ↔ 1 ≤ x 0 :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => by simp [c₂, linha, Restricao.supZ],
    by simp [c₂, linha, Restricao.supZ]⟩⟩

/-- **O mínimo transformado pode não existir** (parte (iv)): com `Z = 1 - xU` e `x ≥ 1`,
a razão é `1/(2x)`, o ínfimo é `0` e nenhum ponto viável, com `t` positivo ou nulo, o atinge. -/
theorem minimo_pode_faltar : sInf (num c₂ '' viavelT c₂ X) = 0 ∧
    ¬ ∃ q ∈ viavelT c₂ X, ∀ p ∈ viavelT c₂ X, num c₂ q ≤ num c₂ p := by
  have hr : ∀ t : ℝ, 1 ≤ t → razao c₂ ![t] = 1 / (2 * t) := fun t ht => by
    have h3 : (c₂ 0).supZ ![t] = 1 := by simp [c₂, linha, Restricao.supZ]
    simp only [razao, Fin.sum_univ_one]
    rw [h3, div_one, EZpos_c₂ ht]
  constructor
  · rw [inf_transformado]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf ?_ ?_)
    · have h1 : (1 : ℝ) ≤ 1 + 1 / ε := by linarith [one_div_pos.2 hε]
      have hb : BddBelow (razao c₂ '' faixa c₂ X) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have := (faixa_c₂ x).1 hx
        rw [um_var x, hr _ this]
        positivity
      refine (csInf_le hb ⟨![1 + 1 / ε], (faixa_c₂ _).2 (by simpa using h1), rfl⟩).trans ?_
      · rw [hr _ h1, div_le_iff₀ (by positivity)]
        have : ε * (1 / ε) = 1 := by field_simp
        nlinarith
    · exact ⟨_, ![1], (faixa_c₂ _).2 (by simp), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have := (faixa_c₂ x).1 hx
      rw [um_var x, hr _ this]
      positivity
  · rintro ⟨q, hq, hmin⟩
    have ht : q.2 = 1 := by
      have := hq.2
      simpa [den, c₂, linha] using this
    obtain ⟨h1, h2⟩ := volta c₂ X_fechado hq (by rw [ht]; exact one_pos)
    obtain ⟨x, hx⟩ : ∃ x, x = q.2⁻¹ • q.1 := ⟨_, rfl⟩
    rw [← hx] at h1 h2
    have hx1 := (faixa_c₂ x).1 h1
    have h3 : ![x 0 + 1] ∈ faixa c₂ X := (faixa_c₂ _).2 (by simp; linarith)
    have h4 := hmin _ (leva c₂ h3).1
    have h5 : razao c₂ x = 1 / (2 * x 0) := by conv_lhs => rw [um_var x, hr _ hx1]
    rw [(leva c₂ h3).2, ← h2, h5, hr _ (by linarith)] at h4
    have : 1 / (2 * (x 0 + 1)) < 1 / (2 * x 0) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith

end RazaoContra

end Hardness
