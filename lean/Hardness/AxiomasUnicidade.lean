/-
# A nota é o único escore que cumpre os axiomas

Fonte: `docs/Study_of_hardness/main.tex`, Teorema `thm:axioms` e a prova no apêndice
`app:axioms-proof`. Os passos são os do artigo: massas pontuais, leis de suporte finito, leis
quaisquer.
-/
import Hardness.AxiomasDefs

open MeasureTheory Set Filter Topology

namespace Hardness

/-- Passo 1: `h` é a nota nas massas pontuais. -/
theorem h_dirac {h : Dominio → ℝ}
    (h1 : ∀ d : Dominio, (d.P : Measure ℝ) {z | 0 < z} = 0 → h d = 1)
    (h0 : ∀ β (hβ : 0 < β), h (.dirac β β hβ le_rfl) = 0) (h4 : A4 h)
    (t β : ℝ) (hβ : 0 < β) (ht : t ≤ β) :
    h (.dirac t β hβ ht) = (Dominio.dirac t β hβ ht).nota := by
  rw [Dominio.nota_eq, Dominio.mom_dirac, pow_one]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [h1, max_eq_right ht0]
    · simp
    · change Measure.dirac t {z | 0 < z} = 0
      rw [Measure.dirac_apply' t (s := {z : ℝ | 0 < z}) (measurableSet_lt measurable_const measurable_id')]
      simp [ht0]
  · have hc : t / β ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht0 hβ, (div_le_one hβ).2 ht⟩
    have e : Dominio.dirac t β hβ ht = (Dominio.dirac β β hβ le_rfl).encolhe (t / β) hc := by
      refine Dominio.ext (Subtype.ext ?_) rfl
      change Measure.dirac t = (mult (t / β) (ponto β) : Measure ℝ)
      rw [coe_mult]
      change _ = (Measure.dirac β).map _
      rw [Measure.map_dirac' (by fun_prop), div_mul_cancel₀ _ hβ.ne']
    rw [e, h4, h0, max_eq_left ht0.le]
    ring

/-- Passo 2: `h` é a nota nas leis de suporte finito. -/
theorem h_finito {h : Dominio → ℝ} (h3 : A3 h)
    (hd : ∀ t β (hβ : 0 < β) (ht : t ≤ β),
      h (.dirac t β hβ ht) = (Dominio.dirac t β hβ ht).nota)
    (s : Finset ℝ) (d : Dominio) (hs : (d.P : Measure ℝ) (s : Set ℝ)ᶜ = 0) : h d = d.nota := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp at hs
  | insert a s ha ih =>
    by_cases h0 : (d.P : Measure ℝ) {a} = 0
    · refine ih d (measure_mono_null (t := (↑(insert a s) : Set ℝ)ᶜ ∪ {a}) ?_
        (measure_union_null hs h0))
      intro z hz
      by_cases hza : z = a
      · exact Or.inr hza
      · left; simpa [hza] using hz
    have hab : a ≤ d.beta := by
      by_contra hlt
      refine h0 (measure_mono_null ?_ (ae_iff.1 d.ae_le))
      rintro z rfl
      exact hlt
    by_cases h1 : (d.P : Measure ℝ) {a}ᶜ = 0
    · have e : d = .dirac a d.beta d.beta_pos hab := by
        refine Dominio.ext (Subtype.ext ?_) rfl
        change (d.P : Measure ℝ) = Measure.dirac a
        have hu : (d.P : Measure ℝ) {a} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton a)).1 h1
        have hae : ∀ᵐ z ∂(d.P : Measure ℝ), z ∈ ({a} : Set ℝ) := mem_ae_iff.2 h1
        rw [← Measure.restrict_eq_self_of_ae_mem hae,
          Measure.restrict_singleton, hu, one_smul]
      rw [e, hd]
    -- `P = λ δ_a + (1-λ) Q`, com `Q` a lei condicionada a `Z ≠ a`
    set μ : Measure ℝ := (d.P : Measure ℝ) with hμ
    have hc1 : μ {a}ᶜ ≠ ⊤ := measure_ne_top _ _
    let Q : ProbabilityMeasure ℝ := ⟨(μ {a}ᶜ)⁻¹ • μ.restrict {a}ᶜ, ⟨by
      simp [ENNReal.inv_mul_cancel h1 hc1]⟩⟩
    have hQ0 : ∀ S, μ S = 0 → (Q : Measure ℝ) S = 0 := fun S hS => by
      change ((μ {a}ᶜ)⁻¹ • μ.restrict {a}ᶜ) S = 0
      simp [Measure.restrict_le_self.absolutelyContinuous hS]
    let e : Dominio := ⟨Q, d.beta, d.beta_pos, by
      obtain ⟨m, hm⟩ := d.suporte
      exact ⟨m, hQ0 _ hm⟩⟩
    have he : h e = e.nota := by
      refine ih e (measure_mono_null (t := (↑(insert a s) : Set ℝ)ᶜ ∪ {a}) ?_
        (measure_union_null (hQ0 _ hs) ?_))
      · intro z hz
        by_cases hza : z = a
        · exact Or.inr hza
        · left; simpa [hza] using hz
      · change ((μ {a}ᶜ)⁻¹ • μ.restrict {a}ᶜ) {a} = 0
        simp
    have hl : μ.real {a} ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hb : e.beta = (Dominio.dirac a d.beta d.beta_pos hab).beta := rfl
    have hd' : d = .mistura (μ.real {a}) hl (.dirac a d.beta d.beta_pos hab) e hb := by
      refine Dominio.ext (Subtype.ext ?_) rfl
      change μ = ENNReal.ofReal (μ.real {a}) • Measure.dirac a +
        ENNReal.ofReal (1 - μ.real {a}) • ((μ {a}ᶜ)⁻¹ • μ.restrict {a}ᶜ)
      rw [← probReal_compl_eq_one_sub (measurableSet_singleton a), measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal hc1, smul_smul,
        ENNReal.mul_inv_cancel h1 hc1, one_smul, ← Measure.restrict_singleton,
        Measure.restrict_add_restrict_compl (measurableSet_singleton a)]
    rw [hd', h3, hd, he, nota_A3]

/-- Toda lei em `[m, β]` é limite fraco de leis de suporte finito em `[m, β]`. -/
theorem aproxima_finito (P : ProbabilityMeasure ℝ) {m β : ℝ} (hP : (P : Measure ℝ) (Icc m β)ᶜ = 0) :
    ∃ Q : ℕ → ProbabilityMeasure ℝ, (∀ k, (Q k : Measure ℝ) (Icc m β)ᶜ = 0) ∧
      (∀ k, ∃ s : Finset ℝ, (Q k : Measure ℝ) (s : Set ℝ)ᶜ = 0) ∧ Tendsto Q atTop (𝓝 P) := by
  have hne : (Icc m β).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hP
    simp at hP
  have hm : m ∈ Icc m β := ⟨le_rfl, nonempty_Icc.1 hne⟩
  let φ := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id (Icc m β) m hm
  have hφ : ∀ k, AEMeasurable (φ k) (P : Measure ℝ) := fun k => (φ k).measurable.aemeasurable
  have hc : ∀ k, (P.map (φ k) : Measure ℝ) = (P : Measure ℝ).map (φ k) :=
    fun k => ProbabilityMeasure.toMeasure_map _
  refine ⟨fun k => P.map (φ k), fun k => ?_, fun k => ⟨(φ k).range, ?_⟩, ?_⟩
  · rw [hc, Measure.map_apply (φ k).measurable measurableSet_Icc.compl]
    have : φ k ⁻¹' (Icc m β)ᶜ = ∅ := by
      ext z
      simpa using SimpleFunc.approxOn_mem measurable_id hm k z
    simp [this]
  · rw [hc, Measure.map_apply (φ k).measurable (Finset.measurableSet _).compl]
    simp
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp only [hc]
    have : ∀ k, ∫ z, f z ∂(P : Measure ℝ).map (φ k) = ∫ z, f (φ k z) ∂(P : Measure ℝ) := fun k =>
      integral_map (hφ k) f.continuous.aestronglyMeasurable
    simp only [this]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (f.continuous.measurable.comp (φ k).measurable).aestronglyMeasurable)
      (integrable_const _) (fun k => Eventually.of_forall fun z => f.norm_coe_le_norm _) ?_
    filter_upwards [mem_ae_iff.2 hP] with z hz
    exact (f.continuous.tendsto z).comp
      (SimpleFunc.tendsto_approxOn measurable_id hm (subset_closure hz))

/-- **Unicidade, com o mínimo que a prova usa.** De A1 bastam dois pedaços: nota 1 quando
`P(Z > 0) = 0`, e nota 0 em `(δ_β, β)`. Não se usa `h ∈ [0,1]`, nem a volta do "se e só se", nem
A2. A continuidade é a de sequências. -/
theorem unicidade_minima {h : Dominio → ℝ}
    (h1 : ∀ d : Dominio, (d.P : Measure ℝ) {z | 0 < z} = 0 → h d = 1)
    (h0 : ∀ β (hβ : 0 < β), h (.dirac β β hβ le_rfl) = 0)
    (h3 : A3 h) (h4 : A4 h) (hc : ContinuaSeq h) : h = Dominio.nota := by
  funext d
  obtain ⟨m, hm⟩ := d.suporte
  obtain ⟨Q, hQ, hf, hlim⟩ := aproxima_finito d.P hm
  have a := hc d.beta d.beta_pos m Q d.P hQ hm hlim
  have b := (continuaFraca_iff_seq _).1 nota_continua d.beta d.beta_pos m Q d.P hQ hm hlim
  refine tendsto_nhds_unique a (b.congr fun k => ?_)
  obtain ⟨s, hs⟩ := hf k
  exact (h_finito h3 (h_dirac h1 h0 h4) s ⟨Q k, d.beta, d.beta_pos, m, hQ k⟩ hs).symm

/-- **Teorema da representação** (`thm:axioms`): todo escore em `D` com A1, A3,
A4 e continuidade fraca (suportes uniformemente limitados, `β` fixo) é `η(P, β) = 1 - E[Z⁺]/β`, em
todo o `D`. A2 não é usada: é a consequência `A2_redundante`. As
hipóteses são satisfeitas: `nota_cumpre`. -/
theorem unicidade {h : Dominio → ℝ} (h1 : A1 h) (h3 : A3 h) (h4 : A4 h) (hc : ContinuaFraca h) :
    h = Dominio.nota :=
  unicidade_minima (fun d => (h1.2.1 d).2) h1.2.2 h3 h4 ((continuaFraca_iff_seq h).1 hc)

/-- **O teorema inteiro como equivalência**: A1-A4 e a continuidade valem se e só se `h` é a
nota. -/
theorem representacao (h : Dominio → ℝ) :
    (A1 h ∧ A2 h ∧ A3 h ∧ A4 h ∧ ContinuaFraca h) ↔ h = Dominio.nota :=
  ⟨fun H => unicidade H.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2, fun H => H ▸ nota_cumpre⟩

/-- **A2 é desnecessária**: segue de A1, A3, A4 e da continuidade. -/
theorem A2_redundante {h : Dominio → ℝ} (h1 : A1 h) (h3 : A3 h) (h4 : A4 h)
    (hc : ContinuaFraca h) : A2 h := by
  rw [unicidade h1 h3 h4 hc]; exact nota_A2

end Hardness
