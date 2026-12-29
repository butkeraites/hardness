/-
# Axiomas da nota: domínio, axiomas e a prova de que a nota os cumpre

Fonte: `docs/Study_of_hardness/main.tex`, domínio `D`, axiomas A1-A4 e Teorema `thm:axioms`; prova
no apêndice `app:axioms-proof`.

**Continuidade.** O artigo pede continuidade na convergência fraca, com suportes uniformemente
limitados e `β` fixo. `ContinuaFraca` diz isso com a topologia da convergência fraca de
`ProbabilityMeasure ℝ` (mathlib), restrita às leis com suporte em `[m, β]`, para cada `m` e `β`.
`ContinuaSeq` é a versão por sequências. As duas são equivalentes (`continuaFraca_iff_seq`), porque
essa topologia é metrizável em `ℝ`. A unicidade é provada a partir da versão por sequências.
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology

namespace Hardness

/-- O domínio `D` do artigo: `β > 0` e `P` probabilidade de Borel em `ℝ` de
suporte compacto contido em `(-∞, β]`. O suporte é dito por `P([m, β]ᶜ) = 0` para algum `m`;
`suporte_iff` prova que é o mesmo que suporte topológico compacto e contido em `(-∞, β]`. -/
@[ext] structure Dominio where
  P : ProbabilityMeasure ℝ
  beta : ℝ
  beta_pos : 0 < beta
  suporte : ∃ m, (P : Measure ℝ) (Icc m beta)ᶜ = 0

/-- A condição de suporte de `Dominio` é a do artigo ao pé da letra. -/
theorem suporte_iff (P : ProbabilityMeasure ℝ) (β : ℝ) :
    (∃ m, (P : Measure ℝ) (Icc m β)ᶜ = 0) ↔
      IsCompact (P : Measure ℝ).support ∧ (P : Measure ℝ).support ⊆ Iic β := by
  constructor
  · rintro ⟨m, hm⟩
    have h : (P : Measure ℝ).support ⊆ Icc m β :=
      Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.2 hm)
    exact ⟨isCompact_Icc.of_isClosed_subset Measure.isClosed_support h, fun z hz => (h hz).2⟩
  · rintro ⟨hc, hs⟩
    obtain ⟨m, hm⟩ := hc.bddBelow
    refine ⟨m, measure_mono_null (compl_subset_compl.2 fun z hz => ⟨hm hz, hs hz⟩)
      Measure.measure_compl_support⟩

/-! ## Operações sobre leis -/

/-- Massa 1 no ponto `t`. -/
noncomputable def ponto (t : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac t, inferInstance⟩

/-- `λ P + (1-λ) Q`. -/
noncomputable def mist (lam : ℝ) (hl : lam ∈ Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal lam • (P : Measure ℝ) + ENNReal.ofReal (1 - lam) • (Q : Measure ℝ), ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hl.1 (sub_nonneg.2 hl.2)]
    simp⟩⟩

/-- `P ∘ S_c⁻¹`, a lei de `c Z`. -/
noncomputable def mult (c : ℝ) (P : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  P.map (fun z => c * z)

theorem coe_mult (c : ℝ) (P : ProbabilityMeasure ℝ) :
    (mult c P : Measure ℝ) = (P : Measure ℝ).map fun z => c * z :=
  ProbabilityMeasure.toMeasure_map _

theorem mult_compl {c : ℝ} (P : ProbabilityMeasure ℝ) {S T : Set ℝ} (hT : MeasurableSet T)
    (hS : (P : Measure ℝ) Sᶜ = 0) (h : ∀ z ∈ S, c * z ∈ T) : (mult c P : Measure ℝ) Tᶜ = 0 := by
  rw [coe_mult, Measure.map_apply (by fun_prop) hT.compl]
  exact measure_mono_null (t := Sᶜ) (fun z hz hzS => hz (h z hzS)) hS

namespace Dominio

/-- `(δ_t, β)`, para `t ≤ β`. -/
noncomputable def dirac (t β : ℝ) (hβ : 0 < β) (ht : t ≤ β) : Dominio where
  P := ponto t
  beta := β
  beta_pos := hβ
  suporte := ⟨t, by
    change Measure.dirac t _ = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [ht]⟩

/-- `(λ P + (1-λ) Q, β)`, com o mesmo `β` nos dois. -/
noncomputable def mistura (lam : ℝ) (hl : lam ∈ Icc (0 : ℝ) 1) (d e : Dominio)
    (hb : e.beta = d.beta) : Dominio where
  P := mist lam hl d.P e.P
  beta := d.beta
  beta_pos := d.beta_pos
  suporte := by
    obtain ⟨m, hm⟩ := d.suporte
    obtain ⟨m', hm'⟩ := e.suporte
    rw [hb] at hm'
    refine ⟨min m m', ?_⟩
    have h1 : (d.P : Measure ℝ) (Icc (min m m') d.beta)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc_left (min_le_left _ _))) hm
    have h2 : (e.P : Measure ℝ) (Icc (min m m') d.beta)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc_left (min_le_right _ _))) hm'
    change (ENNReal.ofReal lam • (d.P : Measure ℝ) + ENNReal.ofReal (1 - lam) • (e.P : Measure ℝ)) _
      = 0
    simp [h1, h2]

/-- `(P ∘ S_c⁻¹, c β)`: troca de unidade, violação e pior caso juntos. -/
noncomputable def escala (c : ℝ) (hc : 0 < c) (d : Dominio) : Dominio where
  P := mult c d.P
  beta := c * d.beta
  beta_pos := mul_pos hc d.beta_pos
  suporte := by
    obtain ⟨m, hm⟩ := d.suporte
    exact ⟨c * m, mult_compl _ measurableSet_Icc hm fun z hz =>
      ⟨mul_le_mul_of_nonneg_left hz.1 hc.le, mul_le_mul_of_nonneg_left hz.2 hc.le⟩⟩

/-- `(P ∘ S_c⁻¹, β)`, `0 < c ≤ 1`: encolhe a violação e mantém o pior caso. -/
noncomputable def encolhe (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) (d : Dominio) : Dominio where
  P := mult c d.P
  beta := d.beta
  beta_pos := d.beta_pos
  suporte := by
    obtain ⟨m, hm⟩ := d.suporte
    refine ⟨c * m, mult_compl _ measurableSet_Icc hm fun z hz =>
      ⟨mul_le_mul_of_nonneg_left hz.1 hc.1.le, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left hz.2 hc.1.le).trans
      (mul_le_of_le_one_left d.beta_pos.le hc.2)

/-- **A nota de um par** `η(P, β) = 1 - E_P[Z⁺]/β`. -/
noncomputable def nota (d : Dominio) : ℝ := 1 - (∫ z, max z 0 ∂(d.P : Measure ℝ)) / d.beta

end Dominio

/-! ## Os axiomas -/

/-- (A1) Calibração, com as três partes do artigo. -/
def A1 (h : Dominio → ℝ) : Prop :=
  (∀ d, h d ∈ Icc (0 : ℝ) 1) ∧
  (∀ d, h d = 1 ↔ (d.P : Measure ℝ) {z | 0 < z} = 0) ∧
  (∀ β (hβ : 0 < β), h (.dirac β β hβ le_rfl) = 0)

/-- (A2) Invariância por escala. -/
def A2 (h : Dominio → ℝ) : Prop := ∀ c (hc : 0 < c) d, h (d.escala c hc) = h d

/-- (A3) Afinidade em misturas de mesmo `β`. -/
def A3 (h : Dominio → ℝ) : Prop :=
  ∀ lam (hl : lam ∈ Icc (0 : ℝ) 1) d e (hb : e.beta = d.beta),
    h (.mistura lam hl d e hb) = lam * h d + (1 - lam) * h e

/-- (A4) Proporcionalidade da severidade. -/
def A4 (h : Dominio → ℝ) : Prop :=
  ∀ c (hc : c ∈ Ioc (0 : ℝ) 1) d, h (d.encolhe c hc) = 1 - c * (1 - h d)

/-- Continuidade fraca com suporte em `[m, β]` e `β` fixo, na topologia da
convergência fraca da mathlib. -/
def ContinuaFraca (h : Dominio → ℝ) : Prop :=
  ∀ β (hβ : 0 < β) m, Continuous fun P : {P : ProbabilityMeasure ℝ // (P : Measure ℝ) (Icc m β)ᶜ = 0} =>
    h ⟨P.1, β, hβ, m, P.2⟩

/-- A mesma continuidade, por sequências. -/
def ContinuaSeq (h : Dominio → ℝ) : Prop :=
  ∀ β (hβ : 0 < β) m (P : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (hP : ∀ k, (P k : Measure ℝ) (Icc m β)ᶜ = 0) (hQ : (Q : Measure ℝ) (Icc m β)ᶜ = 0),
    Tendsto P atTop (𝓝 Q) →
      Tendsto (fun k => h ⟨P k, β, hβ, m, hP k⟩) atTop (𝓝 (h ⟨Q, β, hβ, m, hQ⟩))

/-- **As duas continuidades são a mesma**, para qualquer escore. -/
theorem continuaFraca_iff_seq (h : Dominio → ℝ) : ContinuaFraca h ↔ ContinuaSeq h := by
  constructor
  · intro H β hβ m P Q hP hQ hlim
    have h1 : Tendsto (fun k => (⟨P k, hP k⟩ :
        {P : ProbabilityMeasure ℝ // (P : Measure ℝ) (Icc m β)ᶜ = 0})) atTop (𝓝 ⟨Q, hQ⟩) :=
      tendsto_subtype_rng.2 hlim
    exact ((H β hβ m).tendsto ⟨Q, hQ⟩).comp h1
  · intro H β hβ m
    rw [continuous_iff_seqContinuous]
    intro P Q hlim
    exact H β hβ m (fun k => (P k).1) Q.1 (fun k => (P k).2) Q.2
      ((continuous_subtypeVal.tendsto Q).comp hlim)

/-! ## Momentos de `Z⁺/β`

Todos os escores deste estudo são funções de `E[(Z⁺/β)^k]`. -/

namespace Dominio

/-- `E_P[f(Z)]`, com `f` contínua, é finita em `D`. -/
theorem integravel (d : Dominio) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (d.P : Measure ℝ) := by
  obtain ⟨m, hm⟩ := d.suporte
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc m d.beta) hf.continuousOn
  have hae : ∀ᵐ z ∂(d.P : Measure ℝ), z ∈ Icc m d.beta := mem_ae_iff.2 hm
  exact Integrable.of_bound hf.aestronglyMeasurable C (hae.mono hC)

theorem ae_le (d : Dominio) : ∀ᵐ z ∂(d.P : Measure ℝ), z ≤ d.beta := by
  obtain ⟨m, hm⟩ := d.suporte
  filter_upwards [mem_ae_iff.2 hm] with z hz using hz.2

/-- `E[(Z⁺/β)^k]`. -/
noncomputable def momento (k : ℕ) (d : Dominio) : ℝ :=
  ∫ z, (max z 0 / d.beta) ^ k ∂(d.P : Measure ℝ)

theorem nota_eq (d : Dominio) : d.nota = 1 - d.momento 1 := by
  simp [nota, momento, integral_div]

theorem integravel_mom (k : ℕ) (d : Dominio) :
    Integrable (fun z => (max z 0 / d.beta) ^ k) (d.P : Measure ℝ) :=
  d.integravel (by fun_prop)

theorem mom_nonneg (k : ℕ) (d : Dominio) : 0 ≤ d.momento k :=
  integral_nonneg fun _ => pow_nonneg (div_nonneg (le_max_right _ _) d.beta_pos.le) k

theorem mom_le_one (k : ℕ) (d : Dominio) : d.momento k ≤ 1 := by
  have h := integral_mono_ae (d.integravel_mom k) (integrable_const (1 : ℝ)) (d.ae_le.mono
    fun _ hz => pow_le_one₀ (div_nonneg (le_max_right _ 0) d.beta_pos.le)
      ((div_le_one d.beta_pos).2 (max_le hz d.beta_pos.le)))
  simpa [momento] using h

theorem mom_eq_zero_iff {k : ℕ} (hk : k ≠ 0) (d : Dominio) :
    d.momento k = 0 ↔ (d.P : Measure ℝ) {z | 0 < z} = 0 := by
  rw [momento, integral_eq_zero_iff_of_nonneg
    (fun z => pow_nonneg (div_nonneg (le_max_right _ _) d.beta_pos.le) k) (d.integravel_mom k)]
  have : {z : ℝ | 0 < z} = {z : ℝ | ¬ z ≤ 0} := by ext; simp
  rw [this, ← ae_iff]
  refine eventually_congr (Eventually.of_forall fun z => ?_)
  simp [hk, d.beta_pos.ne']

@[simp] theorem mom_dirac (k : ℕ) (t β : ℝ) (hβ : 0 < β) (ht : t ≤ β) :
    (dirac t β hβ ht).momento k = (max t 0 / β) ^ k := by
  change ∫ z, (max z 0 / β) ^ k ∂(Measure.dirac t) = _
  simp

theorem mom_mistura (k : ℕ) (lam : ℝ) (hl : lam ∈ Icc (0 : ℝ) 1) (d e : Dominio)
    (hb : e.beta = d.beta) :
    (mistura lam hl d e hb).momento k = lam * d.momento k + (1 - lam) * e.momento k := by
  have h2 := e.integravel_mom k
  unfold momento
  rw [hb] at h2 ⊢
  change ∫ z, (max z 0 / d.beta) ^ k
    ∂(ENNReal.ofReal lam • (d.P : Measure ℝ) + ENNReal.ofReal (1 - lam) • (e.P : Measure ℝ)) = _
  rw [integral_add_measure ((d.integravel_mom k).smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hl.1, ENNReal.toReal_ofReal (sub_nonneg.2 hl.2)]
  rfl

theorem max_mult {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : max (c * z) 0 = c * max z 0 := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

theorem mom_escala (k : ℕ) (c : ℝ) (hc : 0 < c) (d : Dominio) :
    (d.escala c hc).momento k = d.momento k := by
  change ∫ z, (max z 0 / (c * d.beta)) ^ k ∂(mult c d.P : Measure ℝ) = _
  rw [coe_mult, integral_map (by fun_prop) (by fun_prop)]
  simp only [max_mult hc.le, mul_div_mul_left _ _ hc.ne']
  rfl

theorem mom_encolhe (k : ℕ) (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) (d : Dominio) :
    (d.encolhe c hc).momento k = c ^ k * d.momento k := by
  change ∫ z, (max z 0 / d.beta) ^ k ∂(mult c d.P : Measure ℝ) = _
  rw [coe_mult, integral_map (by fun_prop) (by fun_prop), momento, ← integral_const_mul]
  simp only [max_mult hc.1.le, mul_div_assoc, mul_pow]

end Dominio

/-- A média de uma função contínua é contínua na convergência fraca com suporte em `[m, β]`. -/
theorem continua_media {f : ℝ → ℝ} (hf : Continuous f) (m β : ℝ) :
    Continuous fun P : {P : ProbabilityMeasure ℝ // (P : Measure ℝ) (Icc m β)ᶜ = 0} =>
      ∫ z, f z ∂(P.1 : Measure ℝ) := by
  let g : ℝ → ℝ := fun z => f (max m (min z β))
  have hg : Continuous g := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s := uIcc m β) hf.continuousOn
  have hb : ∀ z, ‖g z‖ ≤ C := fun z => hC _ (by
    rw [mem_uIcc]
    rcases le_total m β with h | h
    · exact Or.inl ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩
    · refine Or.inr ⟨h.trans (le_max_left _ _), max_le le_rfl ((min_le_right _ _).trans h)⟩)
  have he : ∀ P : {P : ProbabilityMeasure ℝ // (P : Measure ℝ) (Icc m β)ᶜ = 0},
      ∫ z, f z ∂(P.1 : Measure ℝ) = ∫ z, g z ∂(P.1 : Measure ℝ) := by
    intro P
    have hae : ∀ᵐ z ∂(P.1 : Measure ℝ), z ∈ Icc m β := mem_ae_iff.2 P.2
    exact integral_congr_ae (hae.mono fun z hz => by
      simp only [g, min_eq_left hz.2, max_eq_right hz.1])
  simp only [he]
  rw [continuous_iff_continuousAt]
  intro P
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (continuous_subtypeVal.tendsto P)
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hb)
  exact h

theorem continua_momento (k : ℕ) : ContinuaFraca (Dominio.momento k) := fun β _ m =>
  continua_media (f := fun z => (max z 0 / β) ^ k) (by fun_prop) m β

/-! ## 1. A nota cumpre todos os axiomas -/

/-- **A nota cumpre A1.** -/
theorem nota_A1 : A1 Dominio.nota := by
  refine ⟨fun d => ?_, fun d => ?_, fun β hβ => ?_⟩
  · rw [d.nota_eq]
    exact ⟨sub_nonneg.2 (d.mom_le_one 1), sub_le_self _ (d.mom_nonneg 1)⟩
  · rw [d.nota_eq, sub_eq_self, d.mom_eq_zero_iff one_ne_zero]
  · rw [Dominio.nota_eq, Dominio.mom_dirac, max_eq_left hβ.le, div_self hβ.ne']
    simp

/-- **A nota cumpre A2.** -/
theorem nota_A2 : A2 Dominio.nota := fun c hc d => by
  rw [Dominio.nota_eq, Dominio.nota_eq, Dominio.mom_escala]

/-- **A nota cumpre A3.** -/
theorem nota_A3 : A3 Dominio.nota := fun lam hl d e hb => by
  simp only [Dominio.nota_eq, Dominio.mom_mistura]; ring

/-- **A nota cumpre A4.** -/
theorem nota_A4 : A4 Dominio.nota := fun c hc d => by
  simp only [Dominio.nota_eq, Dominio.mom_encolhe]; ring

/-- **A nota é contínua na convergência fraca**, suporte em `[m, β]`, `β` fixo. -/
theorem nota_continua : ContinuaFraca Dominio.nota := by
  intro β hβ m
  have h := continua_momento 1 β hβ m
  have h2 := (continuous_const (y := (1 : ℝ))).sub h
  refine h2.congr fun P => ?_
  exact (Dominio.nota_eq _).symm

/-- **As hipóteses do teorema são consistentes**: algum escore cumpre todas (a nota).
Primeira metade do Teorema `thm:axioms`. -/
theorem nota_cumpre : A1 Dominio.nota ∧ A2 Dominio.nota ∧ A3 Dominio.nota ∧ A4 Dominio.nota ∧
    ContinuaFraca Dominio.nota :=
  ⟨nota_A1, nota_A2, nota_A3, nota_A4, nota_continua⟩

/-- Exemplo: metade da massa em `-1` e metade em `1`, com `β = 2`, tem nota `3/4`. As
hipóteses são só as contas `0 < 2`, `-1 ≤ 2`, `1 ≤ 2`, `1/2 ∈ [0,1]` e `β` igual nos dois. -/
theorem exemplo_nota (h2 : (0 : ℝ) < 2) (ha : (-1 : ℝ) ≤ 2) (hb : (1 : ℝ) ≤ 2)
    (hl : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    (he : (Dominio.dirac 1 2 h2 hb).beta = (Dominio.dirac (-1) 2 h2 ha).beta) :
    (Dominio.mistura (1 / 2) hl (.dirac (-1) 2 h2 ha) (.dirac 1 2 h2 hb) he).nota = 3 / 4 := by
  rw [nota_A3, Dominio.nota_eq, Dominio.nota_eq, Dominio.mom_dirac, Dominio.mom_dirac]
  norm_num

end Hardness
