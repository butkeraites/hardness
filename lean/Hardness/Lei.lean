/-
# A lei dos dados e a forma reduzida da violação

1. `lei_dados`: o sorteio pelo cubo dá a medida de referência do artigo para uma linha.
2. `Z_eq`, `integral_reduzida`, `p_reduzida`: `Z = supZ - Σ_k larg_k v_k`, com `v` uniforme no cubo.
   A igualdade vale para todo `x`. As larguras são `≥ 0` quando `x ≥ 0` (`larg_nonneg`). A forma
   "Z = β - Y" pede ainda `supZ ≥ 0`: se `supZ < 0`, `β = 0` e as duas diferem.
-/
import Hardness.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set

namespace Hardness

/-- Lei uniforme em `[l, h]`; com largura zero, massa 1 no ponto `l`. -/
noncomputable def uniforme (l h : ℝ) : Measure ℝ :=
  if l < h then (ENNReal.ofReal (h - l))⁻¹ • (volume : Measure ℝ).restrict (Icc l h)
  else Measure.dirac l

theorem map_uniforme {l h : ℝ} (hlh : l ≤ h) :
    ((volume : Measure ℝ).restrict (Icc 0 1)).map (fun t => l + (h - l) * t) = uniforme l h := by
  unfold uniforme
  split_ifs with hlt
  · have hd : 0 < h - l := sub_pos.2 hlt
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.restrict_apply (hs.preimage (by fun_prop)),
      smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    have hpre : (fun t => l + (h - l) * t) ⁻¹' s ∩ Icc 0 1
        = (fun t => (h - l) * t) ⁻¹' ((fun y => l + y) ⁻¹' (s ∩ Icc l h)) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Icc]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h0, h1⟩
        constructor <;> nlinarith
      · rintro ⟨h0, h1⟩
        constructor
        · by_contra hc; nlinarith [not_le.1 hc]
        · by_contra hc; nlinarith [not_le.1 hc]
    rw [hpre, Real.volume_preimage_mul_left hd.ne', measure_preimage_add, abs_of_pos (inv_pos.2 hd),
      ENNReal.ofReal_inv_of_pos hd]
  · have : l = h := le_antisymm hlh (not_lt.1 hlt)
    subst this
    simp [Measure.map_const]

namespace Restricao

variable {n : ℕ} (c : Restricao n)

/-- **O cubo reproduz a medida de referência do artigo** (Definição "Reference measure"): o vetor
`(b, a_1, …, a_n)` sorteado pelo cubo tem por lei o produto das leis uniformes em `[bLo, bHi]` e
`[lo_i, hi_i]`, logo coordenadas independentes e uniformes. Com largura zero a lei é a massa no
ponto. Diferença: trata de uma linha só. O produto do artigo é também sobre as linhas `j`, e a
independência entre linhas não está provada aqui. -/
theorem lei_dados :
    (cubo (n + 1)).map (fun u => (Fin.cons (c.rhs u) (c.coef u) : Fin (n + 1) → ℝ)) =
      Measure.pi fun k => uniforme ((Fin.cons c.bLo c.lo : Fin (n + 1) → ℝ) k)
        ((Fin.cons c.bHi c.hi : Fin (n + 1) → ℝ) k) := by
  have hle : ∀ k, (Fin.cons c.bLo c.lo : Fin (n + 1) → ℝ) k ≤
      (Fin.cons c.bHi c.hi : Fin (n + 1) → ℝ) k :=
    fun k => Fin.cases c.bLo_le_bHi c.lo_le_hi k
  have hp : ∀ k, MeasurePreserving
      (fun t => (Fin.cons c.bLo c.lo : Fin (n + 1) → ℝ) k +
        ((Fin.cons c.bHi c.hi : Fin (n + 1) → ℝ) k - (Fin.cons c.bLo c.lo : Fin (n + 1) → ℝ) k) * t)
      ((volume : Measure ℝ).restrict (Icc 0 1))
      (uniforme ((Fin.cons c.bLo c.lo : Fin (n + 1) → ℝ) k)
        ((Fin.cons c.bHi c.hi : Fin (n + 1) → ℝ) k)) :=
    fun k => ⟨by fun_prop, map_uniforme (hle k)⟩
  have : ∀ k, IsProbabilityMeasure (uniforme ((Fin.cons c.bLo c.lo : Fin (n + 1) → ℝ) k)
        ((Fin.cons c.bHi c.hi : Fin (n + 1) → ℝ) k)) := fun k => by
    rw [← (hp k).map_eq]
    infer_instance
  rw [← (measurePreserving_pi _ _ hp).map_eq, cubo]
  congr 1
  funext u k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [rhs, coef]

/-- Larguras dos termos incertos: `larg 0` é a do lado direito, `larg i.succ` a do termo
`a_i x_i`. -/
def larg (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (c.bHi - c.bLo) fun i => (c.hi i - c.lo i) * x i

theorem larg_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (k) : 0 ≤ c.larg x k := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa [larg] using c.bLo_le_bHi
  · simpa [larg] using mul_nonneg (sub_nonneg.2 (c.lo_le_hi i)) (hx i)

end Restricao

/-- Reflexão das coordenadas dos coeficientes: `v_0 = u_0`, `v_{i+1} = 1 - u_{i+1}`. -/
def reflete {n : ℕ} (u : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (u 0) fun i => 1 - u i.succ

theorem reflete_preserva (n : ℕ) :
    MeasurePreserving (reflete (n := n)) (cubo (n + 1)) (cubo (n + 1)) := by
  have h1 : MeasurePreserving (fun t : ℝ => 1 - t) ((volume : Measure ℝ).restrict (Icc 0 1))
      ((volume : Measure ℝ).restrict (Icc 0 1)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    simpa using this
  have h := measurePreserving_pi (fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Icc 0 1))
    (fun _ => (volume : Measure ℝ).restrict (Icc 0 1))
    (f := Fin.cons id fun _ t => 1 - t)
    (fun k => Fin.cases (MeasurePreserving.id _) (fun _ => h1) k)
  unfold cubo
  convert h using 1
  funext u k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [reflete]

namespace Restricao

variable {n : ℕ} (c : Restricao n)

/-- **Forma reduzida**: `Z = supZ - Σ_k larg_k v_k`, com `v = reflete u`. Igualdade algébrica, para
todo `x`; `supZ` é o supremo de fato e `larg_k ≥ 0` quando `x ≥ 0`. -/
theorem Z_eq (x : Fin n → ℝ) (u : Fin (n + 1) → ℝ) :
    c.Z x u = c.supZ x - ∑ k, c.larg x k * reflete u k := by
  simp only [Z, supZ, coef, rhs, larg, reflete, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have : ∑ i, (c.lo i + (c.hi i - c.lo i) * u i.succ) * x i =
      ∑ i, c.hi i * x i - ∑ i, (c.hi i - c.lo i) * x i * (1 - u i.succ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- A integral de uma função mensurável de `Z` é a integral da mesma função de
`supZ - Σ larg_k v_k`, `v` uniforme no cubo. Para ler como média é preciso que `f(Z)` seja
integrável; se não for, a mathlib dá valor 0 às duas integrais. -/
theorem integral_reduzida (x : Fin n → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f (c.Z x u) ∂cubo (n + 1) =
      ∫ v, f (c.supZ x - ∑ k, c.larg x k * v k) ∂cubo (n + 1) := by
  have h := reflete_preserva n
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable (by
    exact (hf.comp (by fun_prop)).aestronglyMeasurable)]
  simp only [c.Z_eq x]

/-- `p = P(Σ larg_k v_k < sup Z)`, `v` uniforme no cubo. -/
theorem p_reduzida (x : Fin n → ℝ) :
    c.p x = (cubo (n + 1)).real {v | ∑ k, c.larg x k * v k < c.supZ x} := by
  have h := (reflete_preserva n).measureReal_preimage
    (s := {v | ∑ k, c.larg x k * v k < c.supZ x})
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
  rw [← h, p]
  congr 1
  ext u
  simp [c.Z_eq x u]

/-- `E[Z⁺] = E[(sup Z - Σ larg_k v_k)⁺]`, `v` uniforme no cubo. -/
theorem EZpos_reduzida (x : Fin n → ℝ) :
    c.EZpos x = ∫ v, max (c.supZ x - ∑ k, c.larg x k * v k) 0 ∂cubo (n + 1) :=
  c.integral_reduzida x (f := fun z => max z 0) (by fun_prop)

end Restricao

end Hardness
