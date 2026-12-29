/-
# Nota e chance de falha fora da lei uniforme: o núcleo

A violação é `Z = s - S`, com `S = Σ_k V_k`: `s` é o pior caso e `V_k ≥ 0` é a distância do termo
`k` ao seu pior valor. As leis dos `V_k` são quaisquer; só se pede independência entre os termos. O
artigo (`docs/Study_of_hardness/main.tex`) usa a lei uniforme (Definição `def:refmeasure`); aqui
a lei de cada termo é qualquer.

* `Cota a ν`: a cota `p ≤ (a+1)(1-η)` vale para um termo sozinho de lei `ν`, em todo pior caso `s`.
* `cota_soma`: se cada termo cumpre `Cota (a k)`, a soma cumpre a cota com `Σ a_k + 1`.
* `CotaPotencia a ν`: `t^a P(V ≤ v) ≤ P(V ≤ t v)`, a condição do encolhimento. Implica `Cota a ν`.
-/
import Hardness.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Set

namespace Hardness

namespace Leis

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Nota da violação `Z = s - S`, com pior caso `s`: `1 - E[(s-S)⁺]/s` se `s > 0`, e `1` se não. -/
noncomputable def nota (μ : Measure Ω) (S : Ω → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then 1 - (∫ ω, max (s - S ω) 0 ∂μ) / s else 1

/-- Chance de falha `P(Z > 0) = P(S < s)`. -/
noncomputable def falha (μ : Measure Ω) (S : Ω → ℝ) (s : ℝ) : ℝ := μ.real {ω | S ω < s}

/-- **A condição sobre a lei de um termo**: `s P(V < s) ≤ (a+1) E[(s-V)⁺]` para todo `s > 0`. -/
def Cota (a : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s * ν.real (Iio s) ≤ (a + 1) * ∫ v, max (s - v) 0 ∂ν

/-- **A condição do encolhimento**: encolher por `t` a distância ao pior caso custa no máximo o
fator `t^a` em probabilidade. A lei uniforme em `[0,r]` cumpre com `a = 1`. -/
def CotaPotencia (a : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → ∀ t : ℝ, 0 < t → t ≤ 1 → t ^ a * ν.real (Iic v) ≤ ν.real (Iic (t * v))

/-! ## Um termo contra o resto -/

/-- Integrando do argumento: `(a+1)(s-v-w)⁺ - (s-w) 1{v+w<s}`. -/
noncomputable def peca (a s : ℝ) (q : ℝ × ℝ) : ℝ :=
  (a + 1) * max (s - (q.1 + q.2)) 0 - if q.1 + q.2 < s then s - q.2 else 0

theorem measurable_peca (a s : ℝ) : Measurable (peca a s) := by
  unfold peca
  refine Measurable.sub (((measurable_const.sub (measurable_fst.add measurable_snd)).max
    measurable_const).const_mul _) (Measurable.ite ?_ (by fun_prop) measurable_const)
  exact measurableSet_lt (by fun_prop) measurable_const

theorem peca_limitada {a s : ℝ} (hs : 0 < s) {q : ℝ × ℝ} (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2) :
    ‖peca a s q‖ ≤ |a + 1| * s + s := by
  unfold peca
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ (0 : ℝ))]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) hs.le) (abs_nonneg _)
  · split_ifs with h
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · simpa using hs.le

theorem integravel_parte {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : Measurable S)
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ S ω) (s : ℝ) : Integrable (fun ω => max (s - S ω) 0) μ := by
  refine Integrable.of_bound (by fun_prop) |s| (h0.mono fun ω h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [le_abs_self s]) (abs_nonneg _)

theorem integral_ind {μ : Measure Ω} {S : Ω → ℝ} (hS : Measurable S) (s r : ℝ) :
    ∫ ω, (if S ω < s then r else 0) ∂μ = r * μ.real {ω | S ω < s} := by
  have hm : MeasurableSet {ω | S ω < s} := measurableSet_lt hS measurable_const
  have := integral_indicator_const (μ := μ) r hm
  rw [smul_eq_mul, mul_comm] at this
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [indicator]

theorem integravel_ind {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → ℝ} (hS : Measurable S)
    (s r : ℝ) : Integrable (fun ω => if S ω < s then r else 0) μ := by
  refine Integrable.of_bound (Measurable.ite (measurableSet_lt hS measurable_const)
    measurable_const measurable_const).aestronglyMeasurable |r|
    (Filter.Eventually.of_forall fun ω => ?_)
  split_ifs <;> simp

theorem interno {a s : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Cota a ν)
    (h0 : ∀ᵐ v ∂ν, 0 ≤ v) (w : ℝ) : 0 ≤ ∫ v, peca a s (v, w) ∂ν := by
  rcases lt_or_ge 0 (s - w) with ht | ht
  · have e : ∀ v, peca a s (v, w)
        = (a + 1) * max (s - w - v) 0 - if v < s - w then s - w else 0 := by
      intro v
      simp only [peca, lt_sub_iff_add_lt]
      congr 3; ring
    simp only [e]
    rw [integral_sub ((integravel_parte (S := fun v => v) measurable_id h0 (s - w)).const_mul _)
      (integravel_ind (S := fun v => v) measurable_id _ _), integral_const_mul,
      integral_ind (S := fun v => v) measurable_id]
    exact sub_nonneg.2 (hν _ ht)
  · refine le_of_eq (Eq.symm (integral_eq_zero_of_ae (h0.mono fun v hv => ?_)))
    have h1 : ¬ v + w < s := by linarith
    have h2 : s - (v + w) ≤ 0 := by linarith
    simp [peca, h1, h2]

/-- Fubini: a condição de um termo sobrevive à soma com um termo independente. -/
theorem termo {a s : ℝ} (hs : 0 < s) {μ : Measure Ω} [IsProbabilityMeasure μ] {X W : Ω → ℝ}
    (hX : Measurable X) (hW : Measurable W) (hi : IndepFun X W μ)
    (hν : Cota a (μ.map X)) (h0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) (h1 : ∀ᵐ ω ∂μ, 0 ≤ W ω) :
    Integrable (fun ω => peca a s (X ω, W ω)) μ ∧ 0 ≤ ∫ ω, peca a s (X ω, W ω) ∂μ := by
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (μ.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 ‹_›
  have hm := measurable_peca a s
  have hXW : Measurable fun ω => (X ω, W ω) := hX.prodMk hW
  have hint : Integrable (fun ω => peca a s (X ω, W ω)) μ :=
    Integrable.of_bound (hm.comp hXW).aestronglyMeasurable (|a + 1| * s + s) (by
      filter_upwards [h0, h1] with ω h h' using peca_limitada hs h h')
  refine ⟨hint, ?_⟩
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).1 hi
  have hint' : Integrable (peca a s) ((μ.map X).prod (μ.map W)) := by
    rw [← hp]
    exact (integrable_map_measure hm.aestronglyMeasurable hXW.aemeasurable).2 hint
  rw [← integral_map (f := peca a s) hXW.aemeasurable hm.aestronglyMeasurable, hp,
    integral_prod_symm _ hint']
  exact integral_nonneg fun w => interno hν
    ((ae_map_iff hX.aemeasurable (measurableSet_le measurable_const measurable_id)).2 h0) w

/-! ## A soma -/

section Soma

variable {ι : Type*} [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : ι → Ω → ℝ}

/-- **A condição passa para a soma, com os `a_k` somados.** Termos independentes, `V_k ≥ 0`, cada
um com `Cota (a_k)`. Então `s P(S < s) ≤ (Σ a_k + 1) E[(s-S)⁺]` para `S = Σ V_k`. -/
theorem cota_soma (hm : ∀ k, Measurable (V k)) (hi : iIndepFun V μ)
    (h0 : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ V k ω) {a : ι → ℝ} (ha : ∀ k, Cota (a k) (μ.map (V k)))
    {s : ℝ} (hs : 0 < s) :
    s * μ.real {ω | ∑ k, V k ω < s} ≤ (∑ k, a k + 1) * ∫ ω, max (s - ∑ k, V k ω) 0 ∂μ := by
  classical
  have hS : Measurable fun ω => ∑ k, V k ω := by fun_prop
  have hS0 : ∀ᵐ ω ∂μ, 0 ≤ ∑ k, V k ω :=
    (ae_all_iff.2 h0).mono fun ω h => Finset.sum_nonneg fun k _ => h k
  have hk : ∀ k, Integrable (fun ω => peca (a k) s (V k ω, ∑ j ∈ Finset.univ.erase k, V j ω)) μ ∧
      0 ≤ ∫ ω, peca (a k) s (V k ω, ∑ j ∈ Finset.univ.erase k, V j ω) ∂μ := by
    intro k
    refine termo hs (hm k) (by fun_prop) ?_ (ha k) (h0 k)
      ((ae_all_iff.2 h0).mono fun ω h => Finset.sum_nonneg fun k _ => h k)
    have := hi.indepFun_finsetSum_of_notMem hm (s := Finset.univ.erase k) (i := k) (by simp)
    convert this.symm using 1
    funext ω
    simp
  have hsum : ∀ ω, ∑ k, peca (a k) s (V k ω, ∑ j ∈ Finset.univ.erase k, V j ω)
      = (∑ k, a k + 1) * max (s - ∑ k, V k ω) 0 - if ∑ k, V k ω < s then s else 0 := by
    intro ω
    have e : ∀ k, V k ω + ∑ j ∈ Finset.univ.erase k, V j ω = ∑ j, V j ω := fun k =>
      Finset.add_sum_erase _ (fun j => V j ω) (Finset.mem_univ k)
    simp only [peca, e]
    by_cases h : ∑ k, V k ω < s
    · simp only [h, ite_true, max_eq_left (sub_nonneg.2 h.le)]
      have e2 : ∀ k, (a k + 1) * (s - ∑ k, V k ω) - (s - ∑ j ∈ Finset.univ.erase k, V j ω)
          = a k * (s - ∑ k, V k ω) - V k ω := fun k => by
        have := e k
        linear_combination this
      rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    · simp [h, max_eq_right (sub_nonpos.2 (not_lt.1 h))]
  have hfin : 0 ≤ ∫ ω, ((∑ k, a k + 1) * max (s - ∑ k, V k ω) 0
      - if ∑ k, V k ω < s then s else 0) ∂μ := by
    simp only [← hsum]
    rw [integral_finsetSum _ fun k _ => (hk k).1]
    exact Finset.sum_nonneg fun k _ => (hk k).2
  rw [integral_sub ((integravel_parte hS hS0 s).const_mul _) (integravel_ind hS _ _),
    integral_const_mul, integral_ind hS] at hfin
  linarith

omit [IsProbabilityMeasure μ] in
theorem falha_nonpos {S : Ω → ℝ} (h0 : ∀ᵐ ω ∂μ, 0 ≤ S ω) {s : ℝ} (hs : s ≤ 0) :
    falha μ S s = 0 := by
  have h : μ {ω | S ω < s} = 0 := by
    have := ae_iff.1 h0
    exact measure_mono_null (fun ω (hω : S ω < s) => not_le.2 (hω.trans_le hs)) this
  simp [falha, measureReal_def, h]

omit [IsProbabilityMeasure μ] in
/-- A desigualdade em `s P(S<s)` é a cota `p ≤ C (1-η)`. -/
theorem falha_le_iff {S : Ω → ℝ} {s C : ℝ} (hs : 0 < s) :
    falha μ S s ≤ C * (1 - nota μ S s) ↔
      s * μ.real {ω | S ω < s} ≤ C * ∫ ω, max (s - S ω) 0 ∂μ := by
  rw [nota, ite_eq_left hs, sub_sub_cancel, ← mul_div_assoc, le_div_iff₀ hs, mul_comm, falha]

/-- **Forma geral. `p ≤ (Σ_k a_k + 1)(1 - η)` para termos independentes de lei
qualquer que cumpra `Cota (a_k)`.**

`V_k ≥ 0` é a distância do termo `k` ao seu pior valor e `s` é o pior caso da violação `s - Σ V_k`.
Não se pede densidade, suporte limitado, `a_k ≥ 0` nem que as leis sejam iguais. Um termo parado
no pior valor (`V_k = 0`) cumpre com `a_k = 0`; o uniforme, com `a_k = 1`, e volta a constante
`K+1`. -/
theorem falha_le (hm : ∀ k, Measurable (V k)) (hi : iIndepFun V μ)
    (h0 : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ V k ω) {a : ι → ℝ} (ha : ∀ k, Cota (a k) (μ.map (V k))) (s : ℝ) :
    falha μ (fun ω => ∑ k, V k ω) s
      ≤ (∑ k, a k + 1) * (1 - nota μ (fun ω => ∑ k, V k ω) s) := by
  rcases lt_or_ge 0 s with hs | hs
  · exact (falha_le_iff hs).2 (cota_soma hm hi h0 ha hs)
  · rw [falha_nonpos ((ae_all_iff.2 h0).mono fun ω h => Finset.sum_nonneg fun k _ => h k) hs,
      nota, ite_eq_right (not_lt.2 hs)]
    simp

end Soma

/-- **A menor condição por termo.** `Cota a ν` equivale à cota `p ≤ (a+1)(1-η)` com
esse termo sozinho, em todo pior caso `s`. Logo ela é necessária para qualquer garantia que inclua o
caso de um termo só, e por `falha_le` basta para somas, com os `a_k` somados. Não se diz que cada
parcela de uma soma fixa precise cumpri-la. -/
theorem cota_iff {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∀ᵐ v ∂ν, 0 ≤ v) (a : ℝ) :
    Cota a ν ↔ ∀ s, falha ν id s ≤ (a + 1) * (1 - nota ν id s) := by
  constructor
  · intro h s
    rcases lt_or_ge 0 s with hs | hs
    · exact (falha_le_iff hs).2 (h s hs)
    · rw [falha_nonpos (S := id) h0 hs, nota, ite_eq_right (not_lt.2 hs)]; simp
  · exact fun h s hs => (falha_le_iff hs).1 (h s)

/-! ## A condição do encolhimento -/

/-- `E[(s-V)⁺] = s ∫₀¹ P(V ≤ t s) dt` para `V ≥ 0`. -/
theorem media_eq_integral {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∀ᵐ v ∂ν, 0 ≤ v) {s : ℝ}
    (hs : 0 < s) : ∫ v, max (s - v) 0 ∂ν = s * ∫ t in (0 : ℝ)..1, ν.real (Iic (t * s)) := by
  have h1 : ∫ v, max (s - v) 0 ∂ν = ∫ t in (0 : ℝ)..s, ν.real (Iic (s - t)) := by
    rw [(integravel_parte (S := fun v => v) measurable_id h0 s).integral_eq_integral_meas_le
      (Filter.Eventually.of_forall fun _ => le_max_right _ _),
      intervalIntegral.integral_of_le hs.le]
    symm
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := Ioc 0 s) Ioc_subset_Ioi_self]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      change ν.real (Iic (s - t)) = ν.real {v | t ≤ max (s - v) 0}
      congr 1
      ext v
      have : ¬ t ≤ 0 := not_le.2 ht.1
      simp only [mem_Iic, mem_ofPred_eq, le_max_iff, this, or_false]
      constructor <;> intro h <;> linarith
    · rintro t ⟨ht0, ht⟩
      have hst : s < t := by
        by_contra h
        exact ht ⟨ht0, not_lt.1 h⟩
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      refine measure_mono_null (fun v hv => ?_) (ae_iff.1 h0)
      have hv' : t ≤ max (s - v) 0 := hv
      rcases le_max_iff.1 hv' with h | h
      · exact not_le.2 (by linarith)
      · exact absurd h (not_le.2 ht0)
  rw [h1, intervalIntegral.integral_comp_sub_left (fun t => ν.real (Iic t)) s, sub_self, sub_zero,
    intervalIntegral.integral_comp_mul_right (fun t => ν.real (Iic t)) hs.ne']
  simp [hs.ne']

/-- **A condição do encolhimento implica `Cota a`**, para `a ≥ 0`. -/
theorem CotaPotencia.cota {a : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h0 : ∀ᵐ v ∂ν, 0 ≤ v) (h : CotaPotencia a ν) : Cota a ν := by
  intro s hs
  have h1 : ∫ t in (0 : ℝ)..1, t ^ a * ν.real (Iic s) ≤ ∫ t in (0 : ℝ)..1, ν.real (Iic (t * s)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ?_ ?_ fun t ht =>
      h s hs t ht.1 ht.2.le
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
    · exact Monotone.intervalIntegrable fun t t' htt => measureReal_mono
        (Iic_subset_Iic.2 (mul_le_mul_of_nonneg_right htt hs.le))
  rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div, inv_mul_le_iff₀ (by linarith)]
    at h1
  rw [media_eq_integral h0 hs]
  have h2 : ν.real (Iio s) ≤ ν.real (Iic s) := measureReal_mono Iio_subset_Iic_self
  calc s * ν.real (Iio s) ≤ s * ((a + 1) * ∫ t in (0 : ℝ)..1, ν.real (Iic (t * s))) :=
        mul_le_mul_of_nonneg_left (h2.trans h1) hs.le
    _ = _ := by ring

/-! ## Escala -/

/-- Multiplicar um termo por `r ≥ 0` não muda a condição (`a ≥ 0`; `r = 0` é um termo parado). -/
theorem Cota.escala {a : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Cota a ν) {r : ℝ} (hr : 0 ≤ r) : Cota a (ν.map fun v => r * v) := by
  intro s hs
  have hm : Measurable fun v : ℝ => r * v := by fun_prop
  rw [integral_map hm.aemeasurable (by fun_prop), map_measureReal_apply hm measurableSet_Iio]
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, sub_zero, max_eq_left hs.le, integral_const, probReal_univ, one_smul]
    have : ν.real ((fun _ => (0 : ℝ)) ⁻¹' Iio s) ≤ 1 := measureReal_le_one
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left (h (s / r) (div_pos hs hr)) hr.le
    have e1 : (fun v : ℝ => r * v) ⁻¹' Iio s = Iio (s / r) := by
      ext v; simp [lt_div_iff₀' hr]
    have e2 : ∀ v, max (s - r * v) 0 = r * max (s / r - v) 0 := fun v => by
      rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_div_cancel₀ _ hr.ne']
    simp only [e2, integral_const_mul]
    rw [e1]
    calc _ = r * (s / r * ν.real (Iio (s / r))) := by field_simp
      _ ≤ _ := h1
      _ = _ := by ring

/-- O termo parado no pior valor cumpre com `a = 0`. -/
theorem cota_dirac : Cota 0 (Measure.dirac 0) := by
  intro s hs
  simp [hs, hs.le, measureReal_def]

end Leis

end Hardness
