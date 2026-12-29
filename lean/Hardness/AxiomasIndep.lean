/-
# Independência dos axiomas

Fonte: `docs/Study_of_hardness/main.tex`, Teorema `thm:axioms`, parte (iii), e o fim da prova no
apêndice `app:axioms-proof`. Para cada um de A1, A3, A4 e da continuidade, há um escore que cumpre
todos os outros requisitos (e também A2) e falha nesse. Com `Y = Z⁺/β`:

* `semA1`: `1 - E[Y]/2`;
* `semA3`: `1 - √E[Y²]`;
* `semA4`: `1 - E[Y²]`;
* `semCont`: `1 - (E[Y] + E_s[Y])/2`, com `E_s` a integral na parte singular de `P` (Lebesgue).
-/
import Hardness.AxiomasUnicidade
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter Topology

namespace Hardness

/-! ## Sem A1 -/

noncomputable def semA1 (d : Dominio) : ℝ := 1 - d.momento 1 / 2

/-- **A1 não segue dos outros.** `1 - E[Y]/2` cumpre A2, A3, A4 e a continuidade, e dá `1/2`, não
`0`, a `(δ_β, β)`. -/
theorem semA1_so_falha_A1 :
    ¬ A1 semA1 ∧ A2 semA1 ∧ A3 semA1 ∧ A4 semA1 ∧ ContinuaFraca semA1 := by
  refine ⟨fun h => ?_, fun c hc d => ?_, fun lam hl d e hb => ?_, fun c hc d => ?_, ?_⟩
  · have := h.2.2 1 one_pos
    simp [semA1, Dominio.mom_dirac] at this
    norm_num at this
  · simp only [semA1, Dominio.mom_escala]
  · simp only [semA1, Dominio.mom_mistura]; ring
  · simp only [semA1, Dominio.mom_encolhe]; ring
  · intro β hβ m
    exact ((continuous_const (y := (1 : ℝ))).sub ((continua_momento 1 β hβ m).div_const 2)).congr
      fun P => rfl

/-! ## Sem A3 -/

noncomputable def semA3 (d : Dominio) : ℝ := 1 - √(d.momento 2)

/-- **A3 não segue dos outros.** `1 - √E[Y²]` cumpre A1, A2, A4 e a continuidade, e falha A3 na
mistura meio a meio de `δ_1` e `δ_0`, com `β = 1`. -/
theorem semA3_so_falha_A3 :
    A1 semA3 ∧ A2 semA3 ∧ ¬ A3 semA3 ∧ A4 semA3 ∧ ContinuaFraca semA3 := by
  refine ⟨⟨fun d => ?_, fun d => ?_, fun β hβ => ?_⟩, fun c hc d => ?_, fun h => ?_,
    fun c hc d => ?_, ?_⟩
  · exact ⟨sub_nonneg.2 (Real.sqrt_le_one.2 (d.mom_le_one 2)), sub_le_self _ (Real.sqrt_nonneg _)⟩
  · rw [semA3, sub_eq_self, Real.sqrt_eq_zero (d.mom_nonneg 2), d.mom_eq_zero_iff two_ne_zero]
  · simp [semA3, Dominio.mom_dirac, max_eq_left hβ.le, div_self hβ.ne']
  · simp only [semA3, Dominio.mom_escala]
  · have hl : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hb : (Dominio.dirac 0 1 one_pos zero_le_one).beta =
        (Dominio.dirac 1 1 one_pos le_rfl).beta := rfl
    have h1 := h (1 / 2) hl _ _ hb
    simp only [semA3, Dominio.mom_mistura, Dominio.mom_dirac] at h1
    have h2 : √(1 / 2 : ℝ) = 1 / 2 := by
      norm_num at h1 ⊢
      linarith
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [h2] at h3
    norm_num at h3
  · simp only [semA3, Dominio.mom_encolhe]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.1.le]; ring
  · intro β hβ m
    exact ((continuous_const (y := (1 : ℝ))).sub (continua_momento 2 β hβ m).sqrt).congr
      fun P => rfl

/-! ## Sem A4 -/

noncomputable def semA4 (d : Dominio) : ℝ := 1 - d.momento 2

/-- **A4 não segue dos outros.** `1 - E[Y²]` cumpre A1, A2, A3 e a continuidade, e falha A4 em
`δ_1`, `β = 1`, `c = 1/2`. -/
theorem semA4_so_falha_A4 :
    A1 semA4 ∧ A2 semA4 ∧ A3 semA4 ∧ ¬ A4 semA4 ∧ ContinuaFraca semA4 := by
  refine ⟨⟨fun d => ?_, fun d => ?_, fun β hβ => ?_⟩, fun c hc d => ?_, fun lam hl d e hb => ?_,
    fun h => ?_, ?_⟩
  · exact ⟨sub_nonneg.2 (d.mom_le_one 2), sub_le_self _ (d.mom_nonneg 2)⟩
  · rw [semA4, sub_eq_self, d.mom_eq_zero_iff two_ne_zero]
  · simp [semA4, Dominio.mom_dirac, max_eq_left hβ.le, div_self hβ.ne']
  · simp only [semA4, Dominio.mom_escala]
  · simp only [semA4, Dominio.mom_mistura]; ring
  · have hc : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
    have h1 := h (1 / 2) hc (.dirac 1 1 one_pos le_rfl)
    simp only [semA4, Dominio.mom_encolhe, Dominio.mom_dirac] at h1
    norm_num at h1
  · intro β hβ m
    exact ((continuous_const (y := (1 : ℝ))).sub (continua_momento 2 β hβ m)).congr fun P => rfl

/-! ## Sem continuidade -/

/-- A parte singular acompanha a troca de escala. -/
theorem singularPart_mult (μ : Measure ℝ) [IsFiniteMeasure μ] {c : ℝ} (hc : c ≠ 0) :
    (μ.map fun z => c * z).singularPart volume = (μ.singularPart volume).map fun z => c * z := by
  have hm : Measurable fun z : ℝ => c * z := by fun_prop
  conv_lhs => rw [← Measure.singularPart_add_rnDeriv μ volume, Measure.map_add _ _ hm,
    Measure.singularPart_add]
  have h1 : (volume.withDensity (μ.rnDeriv volume)).map (fun z => c * z) ≪ volume := by
    refine ((withDensity_absolutelyContinuous _ _).map hm).trans ?_
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.map_apply hm hs, Real.volume_preimage_mul_left hc, h0, mul_zero]
  rw [Measure.singularPart_eq_zero_of_ac h1, add_zero, Measure.singularPart_eq_self]
  obtain ⟨s, hs, h0, h0'⟩ := Measure.mutuallySingular_singularPart μ volume
  have hm' : Measurable fun z : ℝ => c⁻¹ * z := by fun_prop
  refine ⟨(fun z => c⁻¹ * z) ⁻¹' s, hm' hs, ?_, ?_⟩
  · rw [Measure.map_apply hm (hm' hs)]
    convert h0 using 2
    ext z; simp [inv_mul_cancel_left₀ hc]
  · rw [← preimage_compl, Real.volume_preimage_mul_left (inv_ne_zero hc), h0', mul_zero]

namespace Dominio

/-- `E_s[Z⁺/β]`, na parte de `P` singular em relação a Lebesgue. -/
noncomputable def sing (d : Dominio) : ℝ :=
  ∫ z, (max z 0 / d.beta) ^ 1 ∂(d.P : Measure ℝ).singularPart volume

theorem integravel_sing (d : Dominio) :
    Integrable (fun z => (max z 0 / d.beta) ^ 1) ((d.P : Measure ℝ).singularPart volume) :=
  (d.integravel_mom 1).mono_measure (Measure.singularPart_le _ _)

theorem sing_nonneg (d : Dominio) : 0 ≤ d.sing :=
  integral_nonneg fun _ => pow_nonneg (div_nonneg (le_max_right _ _) d.beta_pos.le) 1

theorem sing_le (d : Dominio) : d.sing ≤ d.momento 1 :=
  integral_mono_measure (Measure.singularPart_le _ _) (Eventually.of_forall fun _ =>
    pow_nonneg (div_nonneg (le_max_right _ _) d.beta_pos.le) 1) (d.integravel_mom 1)

theorem sing_dirac (t β : ℝ) (hβ : 0 < β) (ht : t ≤ β) :
    (dirac t β hβ ht).sing = max t 0 / β := by
  change ∫ z, (max z 0 / β) ^ 1 ∂(Measure.dirac t).singularPart volume = _
  have hs : Measure.dirac t ⟂ₘ (volume : Measure ℝ) :=
    ⟨{t}ᶜ, (measurableSet_singleton t).compl, by simp, by simp⟩
  rw [Measure.singularPart_eq_self.2 hs]
  simp

theorem sing_mistura (lam : ℝ) (hl : lam ∈ Icc (0 : ℝ) 1) (d e : Dominio)
    (hb : e.beta = d.beta) :
    (mistura lam hl d e hb).sing = lam * d.sing + (1 - lam) * e.sing := by
  have h2 := e.integravel_sing
  unfold sing
  rw [hb] at h2 ⊢
  change ∫ z, (max z 0 / d.beta) ^ 1 ∂(lam.toNNReal • (d.P : Measure ℝ) +
    (1 - lam).toNNReal • (e.P : Measure ℝ)).singularPart volume = _
  rw [Measure.singularPart_add, Measure.singularPart_smul, Measure.singularPart_smul,
    integral_add_measure (d.integravel_sing.smul_measure_nnreal) (h2.smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    Real.coe_toNNReal _ hl.1, Real.coe_toNNReal _ (sub_nonneg.2 hl.2)]
  rfl

theorem sing_escala (c : ℝ) (hc : 0 < c) (d : Dominio) : (d.escala c hc).sing = d.sing := by
  change ∫ z, (max z 0 / (c * d.beta)) ^ 1 ∂(mult c d.P : Measure ℝ).singularPart volume = _
  rw [coe_mult, singularPart_mult _ hc.ne', integral_map (by fun_prop) (by fun_prop)]
  simp only [max_mult hc.le, mul_div_mul_left _ _ hc.ne']
  rfl

theorem sing_encolhe (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) (d : Dominio) :
    (d.encolhe c hc).sing = c * d.sing := by
  change ∫ z, (max z 0 / d.beta) ^ 1 ∂(mult c d.P : Measure ℝ).singularPart volume = _
  rw [coe_mult, singularPart_mult _ hc.1.ne', integral_map (by fun_prop) (by fun_prop), sing,
    ← integral_const_mul]
  simp only [max_mult hc.1.le, mul_div_assoc, pow_one]

/-- A uniforme em `[0,1]`, com `β = 1`. -/
noncomputable def unif : Dominio where
  P := ⟨(volume : Measure ℝ).restrict (Icc 0 1), ⟨by simp⟩⟩
  beta := 1
  beta_pos := one_pos
  suporte := ⟨0, by
    change (volume : Measure ℝ).restrict (Icc 0 1) (Icc 0 1)ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    simp⟩

theorem sing_unif : unif.sing = 0 := by
  change ∫ z, (max z 0 / 1) ^ 1 ∂((volume : Measure ℝ).restrict (Icc 0 1)).singularPart volume = 0
  rw [Measure.singularPart_eq_zero_of_ac Measure.restrict_le_self.absolutelyContinuous]
  simp

theorem mom_unif : unif.momento 1 = 1 / 2 := by
  change ∫ z in Icc (0 : ℝ) 1, (max z 0 / 1) ^ 1 = 1 / 2
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun z => z)
    (fun z hz => by simp [hz.1]), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

end Dominio

noncomputable def semCont (d : Dominio) : ℝ := 1 - (d.momento 1 + d.sing) / 2

/-- **A continuidade não segue dos axiomas.** `1 - (E[Y] + E_s[Y])/2` cumpre A1, A2, A3 e A4 e não
é contínuo na convergência fraca: se fosse, seria a nota, pela unicidade, mas na uniforme em `[0,1]`
com `β = 1` ele dá `3/4` e a nota é `1/2`. -/
theorem semCont_so_falha_continuidade :
    A1 semCont ∧ A2 semCont ∧ A3 semCont ∧ A4 semCont ∧ ¬ ContinuaFraca semCont := by
  have a1 : A1 semCont := by
    refine ⟨fun d => ?_, fun d => ?_, fun β hβ => ?_⟩
    · have := d.sing_nonneg; have := d.sing_le; have := d.mom_nonneg 1; have := d.mom_le_one 1
      constructor <;> unfold semCont <;> linarith
    · rw [← d.mom_eq_zero_iff one_ne_zero]
      have := d.sing_nonneg; have := d.sing_le
      unfold semCont
      constructor <;> intro h <;> linarith
    · rw [semCont, Dominio.mom_dirac, Dominio.sing_dirac, max_eq_left hβ.le, div_self hβ.ne']
      norm_num
  have a3 : A3 semCont := fun lam hl d e hb => by
    simp only [semCont, Dominio.mom_mistura, Dominio.sing_mistura]; ring
  have a4 : A4 semCont := fun c hc d => by
    simp only [semCont, Dominio.mom_encolhe, Dominio.sing_encolhe]; ring
  refine ⟨a1, fun c hc d => ?_, a3, a4, fun hcont => ?_⟩
  · simp only [semCont, Dominio.mom_escala, Dominio.sing_escala]
  · have h := congrFun (unicidade a1 a3 a4 hcont) Dominio.unif
    rw [Dominio.nota_eq, semCont, Dominio.sing_unif, Dominio.mom_unif] at h
    norm_num at h

end Hardness
