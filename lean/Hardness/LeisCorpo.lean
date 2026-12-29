/-
# Dados dependentes: uniformes num corpo convexo

Os dados são sorteados em conjunto, com lei uniforme num corpo convexo compacto `C` de volume
positivo (elipsoide, orçamento de incerteza, caixa…), e a violação é uma função afim dos dados. Os
termos podem ser dependentes. Encolher `C` em direção ao pior ponto fica dentro de `C`, por
convexidade, e multiplica o volume por `t^d`: é a condição do encolhimento com `a = d`.
O artigo (`docs/Study_of_hardness/main.tex`) trata a caixa com dados independentes.
-/
import Hardness.Leis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory ProbabilityTheory Set Module

namespace Hardness

namespace Leis

section Corpo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]

/-- Lei uniforme no corpo `C`: volume restrito a `C`, dividido pelo volume de `C`. -/
noncomputable def unifCorpo (C : Set E) : Measure E := vol[|C]

variable {C : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem unifCorpo_prob (hK : IsCompact C) (hv : vol C ≠ 0) :
    IsProbabilityMeasure (unifCorpo vol C) :=
  cond_isProbabilityMeasure_of_finite hv hK.measure_lt_top.ne

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [vol.IsAddHaarMeasure] in
theorem ae_mem_corpo (hK : IsCompact C) : ∀ᵐ u ∂unifCorpo vol C, u ∈ C :=
  ae_cond_mem hK.measurableSet

/-- **O encolhimento em direção ao pior ponto**: se `L` é afim e `u₀ ∈ C` a maximiza em `C`, então
`t^d P(L u₀ - L ≤ v) ≤ P(L u₀ - L ≤ t v)`, com `d` a dimensão do espaço. -/
theorem corpo_potencia (hK : IsCompact C) (hC : Convex ℝ C) (L : E →ᵃ[ℝ] ℝ)
    {u₀ : E} (h0 : u₀ ∈ C) :
    CotaPotencia (finrank ℝ E) ((unifCorpo vol C).map fun u => L u₀ - L u) := by
  intro v _ t ht ht1
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hm : Measurable fun u => L u₀ - L u := by fun_prop
  rw [map_measureReal_apply hm measurableSet_Iic, map_measureReal_apply hm measurableSet_Iic,
    Real.rpow_natCast]
  have hsub : AffineMap.homothety u₀ t '' (C ∩ (fun u => L u₀ - L u) ⁻¹' Iic v)
      ⊆ C ∩ (fun u => L u₀ - L u) ⁻¹' Iic (t * v) := by
    rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
    have e : AffineMap.homothety u₀ t u = AffineMap.lineMap u₀ u t :=
      AffineMap.homothety_eq_lineMap _ _ _
    refine ⟨?_, ?_⟩
    · rw [e]
      exact hC.lineMap_mem h0 h1 ⟨ht.le, ht1⟩
    · have h2' : L u₀ - L u ≤ v := h2
      change L u₀ - L _ ≤ t * v
      rw [e, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      nlinarith
  have h := measure_mono (μ := vol) hsub
  rw [Measure.addHaar_image_homothety, abs_of_nonneg (pow_nonneg ht.le _)] at h
  have h3 := mul_le_mul_right h (vol C)⁻¹
  have h4 : ENNReal.ofReal (t ^ finrank ℝ E) *
      unifCorpo vol C ((fun u => L u₀ - L u) ⁻¹' Iic v)
        ≤ unifCorpo vol C ((fun u => L u₀ - L u) ⁻¹' Iic (t * v)) := by
    rw [unifCorpo, cond_apply hK.measurableSet, cond_apply hK.measurableSet, mul_left_comm]
    exact h3
  have hfin : unifCorpo vol C ((fun u => L u₀ - L u) ⁻¹' Iic (t * v)) ≠ ⊤ := by
    by_cases hv : vol C = 0
    · simp [unifCorpo, cond_eq_zero_of_meas_eq_zero hv]
    · have := unifCorpo_prob vol hK hv
      exact measure_ne_top _ _
  have h5 := ENNReal.toReal_mono hfin h4
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)] at h5

/-- Pior caso da violação `L` no corpo, truncado em zero: o `β` do artigo com `C`
no lugar da caixa. -/
noncomputable def betaCorpo (C : Set E) (L : E →ᵃ[ℝ] ℝ) : ℝ := max (sSup (L '' C)) 0

/-- Nota `1 - E[L⁺]/β`, ou 1 se `β = 0`. -/
noncomputable def notaCorpo (C : Set E) (L : E →ᵃ[ℝ] ℝ) : ℝ :=
  if 0 < betaCorpo C L then 1 - (∫ u, max (L u) 0 ∂unifCorpo vol C) / betaCorpo C L else 1

/-- **Dados dependentes. `p ≤ (d+1)(1-η)` para dados uniformes num corpo convexo.**

`C` é um conjunto convexo e compacto de volume positivo num espaço real de dimensão `d`; os dados
`u` são uniformes em `C`, sem supor independência entre coordenadas; a violação `Z = L u` é
qualquer função afim dos dados. O pior caso é o máximo de `L` em `C`. É a medida de referência do
artigo com a caixa trocada por `C`. -/
theorem falha_corpo (hK : IsCompact C) (hC : Convex ℝ C) (hv : vol C ≠ 0) (L : E →ᵃ[ℝ] ℝ) :
    (unifCorpo vol C).real {u | 0 < L u} ≤ (finrank ℝ E + 1) * (1 - notaCorpo vol C L) := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hP := unifCorpo_prob vol hK hv
  have hne : C.Nonempty := nonempty_of_measure_ne_zero hv
  obtain ⟨u₀, h0, hmax⟩ := hK.exists_isMaxOn hne hLc.continuousOn
  have hg : IsGreatest (L '' C) (L u₀) := ⟨⟨u₀, h0, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  have hm : Measurable fun u => L u₀ - L u := by fun_prop
  have hS0 : ∀ᵐ u ∂unifCorpo vol C, 0 ≤ L u₀ - L u :=
    (ae_mem_corpo vol hK).mono fun u hu => sub_nonneg.2 (hmax hu)
  have hb : betaCorpo C L = max (L u₀) 0 := by rw [betaCorpo, hg.csSup_eq]
  have e1 : (unifCorpo vol C).real {u | 0 < L u}
      = falha (unifCorpo vol C) (fun u => L u₀ - L u) (L u₀) := by
    simp [falha, sub_lt_self_iff]
  rcases le_or_gt (L u₀) 0 with hs | hs
  · rw [e1, falha_nonpos hS0 hs, notaCorpo, hb, max_eq_right hs]
    simp
  · have hprob : IsProbabilityMeasure ((unifCorpo vol C).map fun u => L u₀ - L u) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hP
    have h := (corpo_potencia vol hK hC L h0).cota (Nat.cast_nonneg _)
      ((ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_id)).2 hS0)
      _ hs
    rw [map_measureReal_apply hm measurableSet_Iio, integral_map hm.aemeasurable (by fun_prop)] at h
    have e2 : notaCorpo vol C L = nota (unifCorpo vol C) (fun u => L u₀ - L u) (L u₀) := by
      rw [notaCorpo, hb, max_eq_left hs.le, nota]
      simp only [sub_sub_cancel]
    rw [e1, e2]
    exact (falha_le_iff hs).2 h

/-- Regra de segurança: nota `≥ 1 - ε/(d+1)` garante chance de falha `≤ ε`. -/
theorem falha_corpo_le (hK : IsCompact C) (hC : Convex ℝ C) (hv : vol C ≠ 0) (L : E →ᵃ[ℝ] ℝ)
    {ε : ℝ} (h : 1 - ε / (finrank ℝ E + 1) ≤ notaCorpo vol C L) :
    (unifCorpo vol C).real {u | 0 < L u} ≤ ε := by
  have hd : (0 : ℝ) < finrank ℝ E + 1 := by positivity
  refine (falha_corpo vol hK hC hv L).trans ?_
  rw [← le_div_iff₀' hd]
  linarith

end Corpo

/-! ## Uma linha de PL com dados num corpo convexo -/

/-- A violação `(a, b) ↦ Σ a_i x_i - b`, afim nos dados, para um plano `x` fixo. -/
noncomputable def violacao {n : ℕ} (x : Fin n → ℝ) : (Fin n → ℝ) × ℝ →ᵃ[ℝ] ℝ :=
  ((∑ i, x i • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) ∘ₗ LinearMap.fst ℝ _ _
    - LinearMap.snd ℝ (Fin n → ℝ) ℝ).toAffineMap

theorem violacao_apply {n : ℕ} (x : Fin n → ℝ) (d : (Fin n → ℝ) × ℝ) :
    violacao x d = ∑ i, d.1 i * x i - d.2 := by
  simp [violacao, mul_comm]

/-- **O caso do artigo com dados dependentes.** Uma linha `a·x ≤ b` com `(a, b)` uniforme num corpo
convexo e compacto `C ⊂ ℝⁿ × ℝ` de volume positivo: `P(a·x > b) ≤ (n+2)(1-η)`. A dimensão é `n+1`,
os `n` coeficientes mais `b`. Não pede `x ≥ 0`. -/
theorem falha_linha {n : ℕ} {C : Set ((Fin n → ℝ) × ℝ)} (hK : IsCompact C) (hC : Convex ℝ C)
    (hv : volume C ≠ 0) (x : Fin n → ℝ) :
    (unifCorpo volume C).real {d | d.2 < ∑ i, d.1 i * x i}
      ≤ (n + 2) * (1 - notaCorpo volume C (violacao x)) := by
  have : (volume : Measure ((Fin n → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h := falha_corpo volume hK hC hv (violacao x)
  simp only [violacao_apply, sub_pos, finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin,
    finrank_self, Nat.cast_add, Nat.cast_one] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **Só os coeficientes são incertos** (`b` fixo): a constante cai para `n + 1`. -/
theorem falha_linha_b_fixo {n : ℕ} {C : Set (Fin n → ℝ)} (hK : IsCompact C) (hC : Convex ℝ C)
    (hv : volume C ≠ 0) (x : Fin n → ℝ) (b : ℝ) :
    (unifCorpo volume C).real {a | b < ∑ i, a i * x i}
      ≤ (n + 1) * (1 - notaCorpo volume C
        ((violacao x).comp ((AffineMap.id ℝ (Fin n → ℝ)).prod (AffineMap.const ℝ _ b)))) := by
  have h := falha_corpo volume hK hC hv
    ((violacao x).comp ((AffineMap.id ℝ (Fin n → ℝ)).prod (AffineMap.const ℝ _ b)))
  simpa [violacao_apply] using h

/-! ## Exemplo: elipsoide

Coeficientes uniformes no elipsoide `(a₁-3)² + 4(a₂-2)² ≤ 1`, que não é produto de intervalos. -/

namespace ExemploElipse

/-- O elipsoide. -/
def elipse : Set (Fin 2 → ℝ) := {a | (a 0 - 3) ^ 2 + 4 * (a 1 - 2) ^ 2 ≤ 1}

theorem compacto : IsCompact elipse := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_Icc (fun _ => 0 : Fin 2 → ℝ) (fun _ => 4)).subset fun a ha => ?_
  have ha' : (a 0 - 3) ^ 2 + 4 * (a 1 - 2) ^ 2 ≤ 1 := ha
  constructor <;> intro i <;> fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (a 0 - 3), sq_nonneg (a 1 - 2)]

theorem convexo : Convex ℝ elipse := by
  intro a ha a' ha' s t hs ht hst
  have h1 : (a 0 - 3) ^ 2 + 4 * (a 1 - 2) ^ 2 ≤ 1 := ha
  have h2 : (a' 0 - 3) ^ 2 + 4 * (a' 1 - 2) ^ 2 ≤ 1 := ha'
  change ((s • a + t • a') 0 - 3) ^ 2 + 4 * ((s • a + t • a') 1 - 2) ^ 2 ≤ 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 0 - a' 0)),
    mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 1 - a' 1)), mul_le_mul_of_nonneg_left h1 hs,
    mul_le_mul_of_nonneg_left h2 ht]

theorem volume_pos : volume elipse ≠ 0 := by
  have hU : IsOpen {a : Fin 2 → ℝ | (a 0 - 3) ^ 2 + 4 * (a 1 - 2) ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h : 0 < volume {a : Fin 2 → ℝ | (a 0 - 3) ^ 2 + 4 * (a 1 - 2) ^ 2 < 1} :=
    hU.measure_pos volume ⟨![3, 2], by simp⟩
  have hs : {a : Fin 2 → ℝ | (a 0 - 3) ^ 2 + 4 * (a 1 - 2) ^ 2 < 1} ⊆ elipse :=
    fun a ha => le_of_lt (mem_ofPred_eq ▸ ha)
  exact (h.trans_le (measure_mono hs)).ne'

/-- Para todo plano e todo lado direito, `P(a₁x₁ + a₂x₂ > b) ≤ 3 (1-η)`. -/
example (x : Fin 2 → ℝ) (b : ℝ) :
    (unifCorpo volume elipse).real {a | b < ∑ i, a i * x i}
      ≤ 3 * (1 - notaCorpo volume elipse
        ((violacao x).comp ((AffineMap.id ℝ (Fin 2 → ℝ)).prod (AffineMap.const ℝ _ b)))) := by
  have h := falha_linha_b_fixo compacto convexo volume_pos x b
  norm_num at h ⊢
  exact h

end ExemploElipse

end Leis

end Hardness
