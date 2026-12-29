/-
# Dados uniformes num corpo convexo: o piso, e os dois lados são justos

`falha_corpo` (`LeisCorpo.lean`) dá o teto `p ≤ (d+1)(1-η)`. Aqui: o piso `(1 + 1/d)(1-η) ≤ p`,
quando algum ponto do corpo cumpre a restrição, e um simplex em que os dois lados são atingidos.
-/
import Hardness.LeisCorpo

open MeasureTheory ProbabilityTheory Set Module

namespace Hardness

namespace Leis

/-- `E[Y⁺] = b ∫₀¹ P(Y > t b) dt` se `Y ≤ b` quase certamente e `b > 0`. -/
theorem media_cauda {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} {b : ℝ}
    (hi : Integrable (fun ω => max (Y ω) 0) μ) (hY : ∀ᵐ ω ∂μ, Y ω ≤ b) (hb : 0 < b) :
    ∫ ω, max (Y ω) 0 ∂μ = b * ∫ t in (0 : ℝ)..1, μ.real {ω | t * b < Y ω} := by
  have h1 : ∫ ω, max (Y ω) 0 ∂μ = ∫ t in (0 : ℝ)..b, μ.real {ω | t < Y ω} := by
    rw [hi.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun _ => le_max_right _ _),
      intervalIntegral.integral_of_le hb.le]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := Ioc 0 b) Ioc_subset_Ioi_self]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      congr 1
      ext ω
      simp [not_lt.2 ht.1.le]
    · rintro t ⟨ht0, ht⟩
      have htb : b < t := by
        by_contra h
        exact ht ⟨ht0, not_lt.1 h⟩
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hY)
      have hω' : t < max (Y ω) 0 := hω
      rcases lt_max_iff.1 hω' with h | h
      · exact not_le.2 (htb.trans h)
      · exact absurd h (not_lt.2 (le_of_lt ht0))
  rw [h1, intervalIntegral.integral_comp_mul_right (fun t => μ.real {ω | t < Y ω}) hb.ne']
  simp [hb.ne']

/-- `E[(s-S)⁺] = s ∫₀¹ P(S ≤ t s) dt` para uma variável `S ≥ 0`. -/
theorem media_parte_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} (hm : Measurable S) (h0 : ∀ᵐ ω ∂μ, 0 ≤ S ω) {s : ℝ} (hs : 0 < s) :
    ∫ ω, max (s - S ω) 0 ∂μ = s * ∫ t in (0 : ℝ)..1, μ.real {ω | S ω ≤ t * s} := by
  have hprob : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h := media_eq_integral (ν := μ.map S)
    ((ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_id)).2 h0) hs
  rw [integral_map hm.aemeasurable (by fun_prop)] at h
  rw [h]
  simp only [map_measureReal_apply hm measurableSet_Iic]
  rfl

section Piso

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure] {C : Set E}

/-- O conjunto encolhido por `t` em direção a `u₁ ∈ C` tem `t^d` da probabilidade. -/
theorem corpo_encolhe (hK : IsCompact C) (hv : vol C ≠ 0) {A B : Set E} (u₁ : E) {t : ℝ}
    (ht : 0 ≤ t) (h : AffineMap.homothety u₁ t '' (C ∩ A) ⊆ C ∩ B) :
    t ^ finrank ℝ E * (unifCorpo vol C).real A ≤ (unifCorpo vol C).real B := by
  have hP := unifCorpo_prob vol hK hv
  have h1 := measure_mono (μ := vol) h
  rw [Measure.addHaar_image_homothety, abs_of_nonneg (pow_nonneg ht _)] at h1
  have h2 := mul_le_mul_right h1 (vol C)⁻¹
  have h3 : ENNReal.ofReal (t ^ finrank ℝ E) * unifCorpo vol C A ≤ unifCorpo vol C B := by
    rw [unifCorpo, cond_apply hK.measurableSet, cond_apply hK.measurableSet, mul_left_comm]
    exact h2
  have h4 := ENNReal.toReal_mono (measure_ne_top _ _) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)] at h4

/-- **O piso: `(1 + 1/d)(1-η) ≤ p`** para dados uniformes num corpo convexo compacto
de dimensão `d ≥ 1` e volume positivo, quando **algum ponto do corpo cumpre a restrição**
(`L u₂ ≤ 0`). Escrito sem divisão: `(d+1)(1-η) ≤ d p`. Sem a hipótese é falso
(`piso_falso_sem_folga`). A prova encolhe em direção a um ponto do corpo em que `L = 0`. -/
theorem piso_corpo (hK : IsCompact C) (hC : Convex ℝ C) (hv : vol C ≠ 0) (L : E →ᵃ[ℝ] ℝ)
    {u₂ : E} (h2 : u₂ ∈ C) (hL2 : L u₂ ≤ 0) :
    (finrank ℝ E + 1) * (1 - notaCorpo vol C L)
      ≤ finrank ℝ E * (unifCorpo vol C).real {u | 0 < L u} := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hP := unifCorpo_prob vol hK hv
  obtain ⟨u₀, h0, hmax⟩ := hK.exists_isMaxOn ⟨u₂, h2⟩ hLc.continuousOn
  have hg : IsGreatest (L '' C) (L u₀) := ⟨⟨u₀, h0, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  have hb : betaCorpo C L = max (L u₀) 0 := by rw [betaCorpo, hg.csSup_eq]
  have hp0 : 0 ≤ (unifCorpo vol C).real {u | 0 < L u} := measureReal_nonneg
  rcases le_or_gt (L u₀) 0 with hs | hs
  · rw [notaCorpo, hb, max_eq_right hs]
    simpa using mul_nonneg (Nat.cast_nonneg _) hp0
  -- um ponto de `C` com `L = 0`
  obtain ⟨u₁, h1, hL1⟩ : ∃ u ∈ C, L u = 0 :=
    hC.isPreconnected.intermediate_value h2 h0 hLc.continuousOn ⟨hL2, hs.le⟩
  have hY : ∀ᵐ u ∂unifCorpo vol C, L u ≤ L u₀ := (ae_mem_corpo vol hK).mono fun u hu => hmax hu
  have hi : Integrable (fun u => max (L u) 0) (unifCorpo vol C) :=
    Integrable.of_bound (by fun_prop) (L u₀) (hY.mono fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact max_le hu hs.le)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (unifCorpo vol C).real {u | t * L u₀ < L u}
      ≤ (1 - t ^ finrank ℝ E) * (unifCorpo vol C).real {u | 0 < L u} := by
    intro t ht
    have hsub : AffineMap.homothety u₁ t '' (C ∩ {u | 0 < L u})
        ⊆ C ∩ {u | 0 ≤ L u ∧ L u ≤ t * L u₀ ∧ (0 < t → 0 < L u)} := by
      rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
      have hu'' : 0 < L u := hu'
      have hle : L u ≤ L u₀ := hmax hu
      have e : AffineMap.homothety u₁ t u = AffineMap.lineMap u₁ u t :=
        AffineMap.homothety_eq_lineMap _ _ _
      have e2 : L (AffineMap.homothety u₁ t u) = t * L u := by
        rw [e, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hL1]
        simp
      refine ⟨by rw [e]; exact hC.lineMap_mem h1 hu ht, ?_⟩
      rw [mem_ofPred_eq, e2]
      exact ⟨mul_nonneg ht.1 hu''.le, mul_le_mul_of_nonneg_left hle ht.1, fun h => mul_pos h hu''⟩
    have h3 := corpo_encolhe vol hK hv u₁ ht.1 hsub
    have hmA : MeasurableSet {u | t * L u₀ < L u} := measurableSet_lt measurable_const hLc.measurable
    rcases ht.1.eq_or_lt with rfl | ht0
    · rcases Nat.eq_zero_or_pos (finrank ℝ E) with hd | hd
      · -- dimensão zero: o corpo é um ponto e `L u₁ = 0 < L u₀` é impossível
        have : Subsingleton E := finrank_zero_iff.1 hd
        rw [Subsingleton.elim u₀ u₁, hL1] at hs
        exact absurd hs (lt_irrefl _)
      · simp [hd.ne']
    · have hd : Disjoint {u | t * L u₀ < L u}
          {u | 0 ≤ L u ∧ L u ≤ t * L u₀ ∧ (0 < t → 0 < L u)} := by
        rw [Set.disjoint_left]
        intro u hu hu'
        exact absurd hu'.2.1 (not_le.2 hu)
      have h4 : (unifCorpo vol C).real {u | t * L u₀ < L u} + (unifCorpo vol C).real
          {u | 0 ≤ L u ∧ L u ≤ t * L u₀ ∧ (0 < t → 0 < L u)}
          ≤ (unifCorpo vol C).real {u | 0 < L u} := by
        rw [add_comm, ← measureReal_union hd.symm hmA]
        refine measureReal_mono fun u hu => ?_
        rcases hu with h | h
        · exact h.2.2 ht0
        · exact (mul_pos ht0 hs).trans h
      linarith
  have hanti : IntervalIntegrable (fun t => (unifCorpo vol C).real {u | t * L u₀ < L u})
      volume 0 1 := by
    refine Antitone.intervalIntegrable fun s t hst => measureReal_mono fun u hu => ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hst hs.le) hu
  have hint := intervalIntegral.integral_mono_on zero_le_one hanti
    (Continuous.intervalIntegrable (by fun_prop) 0 1) key
  have hpow : ∫ t in (0 : ℝ)..1, (1 - t ^ finrank ℝ E) * (unifCorpo vol C).real {u | 0 < L u}
      = (1 - 1 / (finrank ℝ E + 1)) * (unifCorpo vol C).real {u | 0 < L u} := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
    simp
  rw [hpow] at hint
  rw [notaCorpo, hb, max_eq_left hs.le, ite_eq_left hs, sub_sub_cancel, media_cauda hi hY hs,
    mul_div_cancel_left₀ _ hs.ne']
  have hd : (0 : ℝ) < finrank ℝ E + 1 := by positivity
  calc _ ≤ (finrank ℝ E + 1 : ℝ) * ((1 - 1 / (finrank ℝ E + 1)) *
        (unifCorpo vol C).real {u | 0 < L u}) := mul_le_mul_of_nonneg_left hint hd.le
    _ = _ := by field_simp; ring

/-- **O piso sem hipótese: `min(1, (1 + 1/d)(1-η)) ≤ p`.** Se nenhum ponto do corpo cumpre a
restrição, `p = 1`; se algum cumpre, vale `piso_corpo`. Mesmo formato do piso da caixa
(`CotaInferior.lean`). Em dimensão 0, `1/d` é 0 na mathlib e o enunciado continua verdadeiro. -/
theorem piso_corpo_min (hK : IsCompact C) (hC : Convex ℝ C) (hv : vol C ≠ 0) (L : E →ᵃ[ℝ] ℝ) :
    min 1 ((1 + 1 / (finrank ℝ E : ℝ)) * (1 - notaCorpo vol C L))
      ≤ (unifCorpo vol C).real {u | 0 < L u} := by
  have hP := unifCorpo_prob vol hK hv
  by_cases h : ∃ u ∈ C, L u ≤ 0
  · obtain ⟨u₂, h2, hL2⟩ := h
    have h1 := piso_corpo vol hK hC hv L h2 hL2
    refine (min_le_right _ _).trans ?_
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with hd | hd
    · rw [hd] at h1 ⊢
      simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, div_zero, add_zero] at h1 ⊢
      exact h1.trans measureReal_nonneg
    · have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1) hd'
      field_simp
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    have h3 : ∀ᵐ u ∂unifCorpo vol C, u ∈ {u | 0 < L u} := (ae_mem_corpo vol hK).mono fun u hu =>
      not_le.1 fun hc => h ⟨u, hu, hc⟩
    have h4 : unifCorpo vol C {u | 0 < L u} = 1 :=
      (measure_congr (Filter.eventuallyEqSet_univ.2 h3)).trans measure_univ
    rw [measureReal_def, h4, ENNReal.toReal_one]

end Piso

/-! ## O simplex: os dois lados com igualdade -/

namespace Simplex

variable (d : ℕ)

/-- O simplex `{u ≥ 0, Σ u_i ≤ 1}` em `ℝ^d`: um cone com vértice em 0. -/
def simplex : Set (Fin d → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

/-- `Σ u_i`, como função afim. O pior caso é a base do cone. -/
noncomputable def soma : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).toAffineMap

/-- `1 - Σ u_i`. O pior caso é o vértice do cone. -/
noncomputable def um_menos_soma : (Fin d → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1 - soma d

variable {d}

theorem soma_apply (u : Fin d → ℝ) : soma d u = ∑ i, u i := by simp [soma]

theorem um_menos_apply (u : Fin d → ℝ) : um_menos_soma d u = 1 - ∑ i, u i := by
  simp [um_menos_soma, soma_apply]

theorem compacto : IsCompact (simplex d) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : simplex d = {u | ∀ i, 0 ≤ u i} ∩ {u | ∑ i, u i ≤ 1} := rfl
    rw [this, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)
  · refine (Metric.isBounded_Icc (0 : Fin d → ℝ) 1).subset fun u hu => ⟨hu.1, fun i => ?_⟩
    exact (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2

theorem convexo : Convex ℝ (simplex d) := by
  intro u hu w hw a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hw.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hw.2 hb]

theorem volume_pos : volume (simplex d) ≠ 0 := by
  have hU : IsOpen ({u : Fin d → ℝ | ∀ i, 0 < u i} ∩ {u | ∑ i, u i < 1}) := by
    refine IsOpen.inter ?_ (isOpen_lt (by fun_prop) continuous_const)
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h : 0 < volume ({u : Fin d → ℝ | ∀ i, 0 < u i} ∩ {u | ∑ i, u i < 1}) := by
    refine hU.measure_pos volume ⟨fun _ => 1 / (d + 1), fun i => by positivity, ?_⟩
    have hd : (0 : ℝ) < d + 1 := by positivity
    simp only [mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one hd]
    linarith
  have hs : {u : Fin d → ℝ | ∀ i, 0 < u i} ∩ {u | ∑ i, u i < 1} ⊆ simplex d :=
    fun u hu => ⟨fun i => (hu.1 i).le, (show ∑ i, u i < 1 from hu.2).le⟩
  exact (h.trans_le (measure_mono hs)).ne'

/-- Lei uniforme no simplex. -/
noncomputable abbrev P (d : ℕ) : Measure (Fin d → ℝ) := unifCorpo volume (simplex d)

instance : IsProbabilityMeasure (P d) := unifCorpo_prob volume compacto volume_pos

/-- `P(Σ u_i ≤ t) = t^d` para `t ∈ (0,1]`. -/
theorem prob_soma {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : (P d).real {u | ∑ i, u i ≤ t} = t ^ d := by
  have e : simplex d ∩ {u | ∑ i, u i ≤ t} = AffineMap.homothety (0 : Fin d → ℝ) t '' simplex d := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : ∑ i, u i ≤ t := h2
      refine ⟨t⁻¹ • u, ⟨fun i => mul_nonneg (inv_pos.2 ht).le (h1.1 i), ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rwa [inv_mul_le_iff₀ ht, mul_one]
      · simp [AffineMap.homothety_apply, smul_smul, ht.ne']
    · rintro ⟨w, hw, rfl⟩
      have h3 : t * ∑ i, w i ≤ t := mul_le_of_le_one_right ht.le hw.2
      have h4 : ∀ i, AffineMap.homothety (0 : Fin d → ℝ) t w i = t * w i := fun i => by
        simp [AffineMap.homothety_apply]
      refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
      · rw [h4]; exact mul_nonneg ht.le (hw.1 i)
      · simp only [h4, ← Finset.mul_sum]; exact h3.trans ht1
      · simp only [mem_ofPred_eq, h4, ← Finset.mul_sum]; exact h3
  have hm : volume (simplex d) ≠ ⊤ := compacto.measure_lt_top.ne
  rw [measureReal_def, P, unifCorpo, cond_apply compacto.measurableSet, e,
    Measure.addHaar_image_homothety, abs_of_nonneg (pow_nonneg ht.le _), mul_left_comm,
    ENNReal.inv_mul_cancel volume_pos hm, mul_one, ENNReal.toReal_ofReal (pow_nonneg ht.le _),
    finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem ae_simplex : ∀ᵐ u ∂P d, u ∈ simplex d := ae_mem_corpo volume compacto

/-- `E[1 - Σ u_i] = 1/(d+1)`. -/
theorem media_um_menos : ∫ u, max (1 - ∑ i, u i) 0 ∂P d = 1 / (d + 1) := by
  rw [media_parte_var (S := fun u : Fin d → ℝ => ∑ i, u i) (by fun_prop)
    (ae_simplex.mono fun u hu => Finset.sum_nonneg fun i _ => hu.1 i) one_pos, one_mul]
  have e : ∫ t in (0 : ℝ)..1, (P d).real {u | ∑ i, u i ≤ t * 1} = ∫ t in (0 : ℝ)..1, t ^ d := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    rw [mul_one]
    exact prob_soma ht.1 ht.2
  rw [e, integral_pow]
  simp

theorem media_soma : ∫ u, max (∑ i, u i) 0 ∂P d = d / (d + 1) := by
  have hc : IsFiniteMeasure (P d) := inferInstance
  have h1 : ∫ u, max (∑ i, u i) 0 ∂P d = ∫ u, (1 - max (1 - ∑ i, u i) 0) ∂P d := by
    refine integral_congr_ae (ae_simplex.mono fun u hu => ?_)
    have h0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => hu.1 i
    simp only [max_eq_left h0, max_eq_left (sub_nonneg.2 hu.2)]
    ring
  have hi : Integrable (fun u : Fin d → ℝ => max (1 - ∑ i, u i) 0) (P d) :=
    integravel_parte (by fun_prop)
      (ae_simplex.mono fun u hu => Finset.sum_nonneg fun i _ => hu.1 i) 1
  rw [h1, integral_sub (integrable_const _) hi, media_um_menos]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  simp
  field_simp
  ring

theorem beta_um_menos : betaCorpo (simplex d) (um_menos_soma d) = 1 := by
  have h : IsGreatest (um_menos_soma d '' simplex d) 1 := by
    refine ⟨⟨0, ⟨fun _ => le_rfl, by simp⟩, by simp [um_menos_apply]⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [um_menos_apply]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hu.1 i]
  rw [betaCorpo, h.csSup_eq]; norm_num

theorem beta_soma (hd : 1 ≤ d) : betaCorpo (simplex d) (soma d) = 1 := by
  have h : IsGreatest (soma d '' simplex d) 1 := by
    refine ⟨⟨Pi.single ⟨0, hd⟩ 1, ⟨fun i => ?_, by simp⟩, by simp [soma_apply]⟩, ?_⟩
    · by_cases h : i = ⟨0, hd⟩
      · subst h; simp
      · simp [h]
    · rintro _ ⟨u, hu, rfl⟩
      rw [soma_apply]; exact hu.2
  rw [betaCorpo, h.csSup_eq]; norm_num

/-- **O teto é justo em toda dimensão `d`.** No simplex com o vértice no pior caso
(`L = 1 - Σ u_i`), `η = d/(d+1)`, `p = 1` e portanto `p = (d+1)(1-η)`. -/
theorem teto_atingido : notaCorpo volume (simplex d) (um_menos_soma d) = d / (d + 1) ∧
    (P d).real {u | 0 < um_menos_soma d u} = 1 ∧
    (P d).real {u | 0 < um_menos_soma d u}
      = (d + 1) * (1 - notaCorpo volume (simplex d) (um_menos_soma d)) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have h1 : notaCorpo volume (simplex d) (um_menos_soma d) = d / (d + 1) := by
    rw [notaCorpo, beta_um_menos, ite_eq_left one_pos, div_one]
    simp only [um_menos_apply]
    rw [media_um_menos]; field_simp; ring
  have h2 : (P d).real {u | 0 < um_menos_soma d u} = 1 := by
    refine le_antisymm measureReal_le_one ?_
    have hc : Filter.Tendsto (fun t : ℝ => t ^ d) (nhdsWithin 1 (Iio 1)) (nhds 1) :=
      ((continuous_pow d).tendsto' 1 1 (one_pow d)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht
    rw [← prob_soma ht.1 ht.2.le]
    refine measureReal_mono fun u hu => ?_
    have hu' : ∑ i, u i ≤ t := hu
    rw [mem_ofPred_eq, um_menos_apply]
    linarith [ht.2]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; field_simp; ring

/-- **O piso é justo em toda dimensão `d ≥ 1`.** No simplex com a base no pior caso
(`L = Σ u_i`), `η = 1/(d+1)`, `p = 1` e `(d+1)(1-η) = d p`. O vértice cumpre a restrição, como
pede `piso_corpo`. -/
theorem piso_atingido (hd : 1 ≤ d) : notaCorpo volume (simplex d) (soma d) = 1 / (d + 1) ∧
    (P d).real {u | 0 < soma d u} = 1 ∧ (0 ∈ simplex d ∧ soma d 0 ≤ 0) ∧
    (d + 1) * (1 - notaCorpo volume (simplex d) (soma d))
      = d * (P d).real {u | 0 < soma d u} := by
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have h1 : notaCorpo volume (simplex d) (soma d) = 1 / (d + 1) := by
    rw [notaCorpo, beta_soma hd, ite_eq_left one_pos, div_one]
    simp only [soma_apply]
    rw [media_soma]; field_simp; ring
  have h2 : (P d).real {u | 0 < soma d u} = 1 := by
    refine le_antisymm measureReal_le_one ?_
    have hc : Filter.Tendsto (fun t : ℝ => 1 - t ^ d) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      refine (Continuous.tendsto' (by fun_prop) 0 1 ?_).mono_left nhdsWithin_le_nhds
      simp [Nat.one_le_iff_ne_zero.1 hd]
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
    rw [← prob_soma (d := d) ht.1 ht.2.le, ← probReal_compl_eq_one_sub
      (measurableSet_le (by fun_prop) measurable_const)]
    refine measureReal_mono fun u hu => ?_
    have hu' : ¬ ∑ i, u i ≤ t := hu
    rw [mem_ofPred_eq, soma_apply]
    linarith [ht.1, not_le.1 hu']
  refine ⟨h1, h2, ⟨⟨fun _ => le_rfl, by simp⟩, by simp [soma_apply]⟩, ?_⟩
  rw [h1, h2]; field_simp; ring

/-- **O piso com fator 2, que vale na caixa (`p_ge_two_mul_of_infZ`), cai em corpo convexo** para
toda dimensão `d ≥ 2`: no simplex, `p < 2(1-η)`, embora o vértice cumpra a restrição. -/
theorem fator_dois_falso (hd : 2 ≤ d) : (0 ∈ simplex d ∧ soma d 0 ≤ 0) ∧
    (P d).real {u | 0 < soma d u} < 2 * (1 - notaCorpo volume (simplex d) (soma d)) := by
  obtain ⟨h1, h2, h3, -⟩ := piso_atingido (d := d) (by omega)
  refine ⟨h3, ?_⟩
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [h1, h2, one_sub_div hd1.ne', ← mul_div_assoc, lt_div_iff₀ hd1]
  linarith

/-- **Sem o `min` e sem um ponto que cumpra a restrição, o piso é falso**: no simplex com
`L = 1 + Σ u_i` em dimensão 1, `L ∈ [1,2]`, `p = 1` e `(d+1)(1-η) = 3/2 > d p = 1`. -/
theorem piso_falso_sem_folga :
    (P 1).real {u | 0 < (AffineMap.const ℝ _ 1 + soma 1 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) u} = 1 ∧
    ((1 : ℕ) + 1 : ℝ) * (1 - notaCorpo volume (simplex 1) (AffineMap.const ℝ _ 1 + soma 1))
      = 3 / 2 := by
  have e : ∀ u, (AffineMap.const ℝ _ 1 + soma 1 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) u = 1 + ∑ i, u i :=
    fun u => by simp [soma_apply]
  have hb : betaCorpo (simplex 1) (AffineMap.const ℝ _ 1 + soma 1) = 2 := by
    have h : IsGreatest ((AffineMap.const ℝ _ 1 + soma 1 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) '' simplex 1) 2 := by
      refine ⟨⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩, by rw [e]; norm_num⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      rw [e]; linarith [hu.2]
    rw [betaCorpo, h.csSup_eq]; norm_num
  constructor
  · have h : ∀ᵐ u ∂P 1, u ∈ {u | 0 < (AffineMap.const ℝ _ 1 + soma 1 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) u} :=
      ae_simplex.mono fun u hu => by
        rw [mem_ofPred_eq, e]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hu.1 i]
    have h1 : P 1 {u | 0 < (AffineMap.const ℝ _ 1 + soma 1 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) u} = 1 :=
      (measure_congr (Filter.eventuallyEqSet_univ.2 h)).trans measure_univ
    rw [measureReal_def, h1, ENNReal.toReal_one]
  · have hi : Integrable (fun u : Fin 1 → ℝ => max (∑ i, u i) 0) (P 1) :=
      Integrable.of_bound (by fun_prop) 1 (ae_simplex.mono fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact max_le hu.2 zero_le_one)
    have hE : ∫ u, max ((AffineMap.const ℝ _ 1 + soma 1 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) u) 0 ∂P 1
        = 3 / 2 := by
      have h1 : ∫ u, max ((AffineMap.const ℝ _ 1 + soma 1 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) u) 0 ∂P 1
          = ∫ u, (1 + max (∑ i, u i) 0) ∂P 1 := by
        refine integral_congr_ae (ae_simplex.mono fun u hu => ?_)
        have h0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => hu.1 i
        simp only [e, max_eq_left h0, max_eq_left (by linarith : 0 ≤ 1 + ∑ i, u i)]
      rw [h1, integral_add (integrable_const _) hi, media_soma]
      norm_num
    rw [notaCorpo, hb, ite_eq_left two_pos, hE]
    norm_num

end Simplex

end Leis

end Hardness
