/-
# Propriedades básicas do Hardness

Fonte: `docs/Study_of_hardness/main.tex`. Hipótese comum: `x ≥ 0`, como no artigo.
-/
import Hardness.Defs
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace Hardness

/-! ## O cubo -/

section Cubo

variable {k : ℕ}

instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure (cubo k) := by unfold cubo; infer_instance

theorem cubo_eq_restrict : cubo k = (volume : Measure (Fin k → ℝ)).restrict (Icc 0 1) := by
  rw [cubo, volume_pi, ← Measure.restrict_pi_pi, pi_univ_Icc]
  rfl

theorem ae_mem_cubo : ∀ᵐ u ∂cubo k, ∀ i, u i ∈ Icc (0 : ℝ) 1 := by
  rw [cubo_eq_restrict]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu i
  exact ⟨hu.1 i, hu.2 i⟩

theorem integravel_cubo {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) : Integrable f (cubo k) := by
  rw [cubo_eq_restrict]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

/-- Integral de uma função de uma só coordenada. -/
theorem integral_coord (i : Fin k) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u, f (u i) ∂cubo k = ∫ t in Icc (0 : ℝ) 1, f t := by
  have h := (measurePreserving_eval (fun _ : Fin k => (volume : Measure ℝ).restrict (Icc 0 1)) i)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem integral_id_Icc : ∫ t in Icc (0 : ℝ) 1, t = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- Média de uma soma ponderada de uniformes. -/
theorem integral_soma (a : Fin k → ℝ) : ∫ v, ∑ i, a i * v i ∂cubo k = (∑ i, a i) / 2 := by
  rw [integral_finsetSum _ fun i _ => integravel_cubo (by fun_prop), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_coord i continuous_id']
  rw [integral_id_Icc]; ring

/-- Fubini: separa a primeira coordenada. -/
theorem integral_cubo_succ {f : (Fin (k + 1) → ℝ) → ℝ} (hf : Integrable f (cubo (k + 1))) :
    Integrable (fun s => ∫ v, f (Fin.cons s v) ∂cubo k) ((volume : Measure ℝ).restrict (Icc 0 1)) ∧
    ∫ u, f u ∂cubo (k + 1) = ∫ s in Icc (0 : ℝ) 1, ∫ v, f (Fin.cons s v) ∂cubo k := by
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => (volume : Measure ℝ).restrict (Icc 0 1)) 0).symm
  have hc : ∀ q : ℝ × (Fin k → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm q = Fin.cons q.1 q.2 := by
    intro q; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hf' := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  have hi := h.integral_comp' f
  simp only [Function.comp_def, hc] at hf' hi
  refine ⟨hf'.integral_prod_left, ?_⟩
  unfold cubo at *
  rw [← hi]
  exact integral_prod _ hf'

/-- Uma função contínua positiva em algum ponto do cubo é positiva com probabilidade positiva. -/
theorem cubo_pos {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) {u₀ : Fin k → ℝ}
    (hu₀ : ∀ i, u₀ i ∈ Icc (0 : ℝ) 1) (h : 0 < f u₀) : 0 < cubo k {u | 0 < f u} := by
  have hU : IsOpen {u | 0 < f u} := isOpen_lt continuous_const hf
  have hS : IsOpen (univ.pi fun _ : Fin k => Ioo (0 : ℝ) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hcl : u₀ ∈ closure (univ.pi fun _ : Fin k => Ioo (0 : ℝ) 1) := by
    rw [closure_pi_set]
    intro i _
    rw [closure_Ioo zero_ne_one]
    exact hu₀ i
  have hne := mem_closure_iff.1 hcl _ hU h
  rw [cubo_eq_restrict, Measure.restrict_apply hU.measurableSet]
  refine ((hU.inter hS).measure_pos volume hne).trans_le (measure_mono ?_)
  rintro u ⟨h1, h2⟩
  exact ⟨h1, fun i => (h2 i trivial).1.le, fun i => (h2 i trivial).2.le⟩

end Cubo

/-! ## A violação -/

namespace Restricao

variable {n : ℕ} (c : Restricao n) {x : Fin n → ℝ}

@[fun_prop]
theorem continuous_Z (x : Fin n → ℝ) : Continuous (c.Z x) := by
  unfold Z coef rhs; fun_prop

theorem integravel_Zpos (x : Fin n → ℝ) :
    Integrable (fun u => max (c.Z x u) 0) (cubo (n + 1)) :=
  integravel_cubo (by fun_prop)

theorem Z_le_supZ (hx : ∀ i, 0 ≤ x i) {u : Fin (n + 1) → ℝ} (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    c.Z x u ≤ c.supZ x := by
  unfold Z supZ coef rhs
  have h0 : 0 ≤ (c.bHi - c.bLo) * u 0 := mul_nonneg (sub_nonneg.2 c.bLo_le_bHi) (hu 0).1
  have : ∑ i, (c.lo i + (c.hi i - c.lo i) * u i.succ) * x i ≤ ∑ i, c.hi i * x i := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hx i)
    nlinarith [c.lo_le_hi i, (hu i.succ).2]
  linarith

/-- O canto adverso do cubo: lado direito mínimo, coeficientes máximos. -/
def canto (n : ℕ) : Fin (n + 1) → ℝ := Fin.cons 0 fun _ => 1

theorem canto_mem (i : Fin (n + 1)) : canto n i ∈ Icc (0 : ℝ) 1 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [canto]

theorem Z_canto (x : Fin n → ℝ) : c.Z x (canto n) = c.supZ x := by
  simp [Z, supZ, coef, rhs, canto]

/-- **O pior caso é o supremo de fato, e é atingido.** Para `x ≥ 0`, `Σ hi_i x_i - bLo` é o maior
valor de `Z` no cubo. Artigo: eq. `eq:beta-explicit`. -/
theorem isGreatest_supZ (hx : ∀ i, 0 ≤ x i) :
    IsGreatest (c.Z x '' {u | ∀ i, u i ∈ Icc (0 : ℝ) 1}) (c.supZ x) :=
  ⟨⟨canto n, canto_mem, c.Z_canto x⟩, by rintro _ ⟨u, hu, rfl⟩; exact c.Z_le_supZ hx hu⟩

/-- A caixa de dados do artigo, `{(a, b) : a_i ∈ [lo_i, hi_i], b ∈ [bLo, bHi]}`. -/
def caixa : Set ((Fin n → ℝ) × ℝ) :=
  {d | (∀ i, d.1 i ∈ Icc (c.lo i) (c.hi i)) ∧ d.2 ∈ Icc c.bLo c.bHi}

/-- **O mesmo supremo, escrito direto na caixa de dados**, sem passar pelo cubo:
`β = max(sup {Σ a_i x_i - b : (a, b) na caixa}, 0)`, que é a definição do artigo ao pé da letra. -/
theorem isGreatest_supZ_caixa (hx : ∀ i, 0 ≤ x i) :
    IsGreatest ((fun d : (Fin n → ℝ) × ℝ => ∑ i, d.1 i * x i - d.2) '' c.caixa) (c.supZ x) := by
  refine ⟨⟨(c.hi, c.bLo), ⟨fun i => ⟨c.lo_le_hi i, le_rfl⟩, le_rfl, c.bLo_le_bHi⟩, rfl⟩, ?_⟩
  rintro _ ⟨d, ⟨ha, hb⟩, rfl⟩
  exact sub_le_sub (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i).2 (hx i)) hb.1

theorem beta_eq_sSup (hx : ∀ i, 0 ≤ x i) :
    c.beta x =
      max (sSup ((fun d : (Fin n → ℝ) × ℝ => ∑ i, d.1 i * x i - d.2) '' c.caixa)) 0 := by
  rw [(c.isGreatest_supZ_caixa hx).csSup_eq, beta]

theorem beta_nonneg (x : Fin n → ℝ) : 0 ≤ c.beta x := le_max_right _ _

theorem ae_Z_le_beta (hx : ∀ i, 0 ≤ x i) : ∀ᵐ u ∂cubo (n + 1), c.Z x u ≤ c.beta x := by
  filter_upwards [ae_mem_cubo] with u hu
  exact (c.Z_le_supZ hx hu).trans (le_max_left _ _)

theorem EZpos_nonneg (x : Fin n → ℝ) : 0 ≤ c.EZpos x := integral_nonneg fun _ => le_max_right _ _

theorem EZpos_le_beta (hx : ∀ i, 0 ≤ x i) : c.EZpos x ≤ c.beta x := by
  have h := integral_mono_ae (c.integravel_Zpos x) (integrable_const (c.beta x))
    ((c.ae_Z_le_beta hx).mono fun u hu => max_le hu (c.beta_nonneg x))
  simpa [EZpos] using h

theorem p_nonneg (x : Fin n → ℝ) : 0 ≤ c.p x := measureReal_nonneg

theorem p_le_one (x : Fin n → ℝ) : c.p x ≤ 1 := measureReal_le_one

/-! ## (a) Limites -/

/-- **Nota entre 0 e 1, por restrição.** Artigo: Proposição "Boundedness". -/
theorem eta_mem_Icc (hx : ∀ i, 0 ≤ x i) : c.eta x ∈ Icc (0 : ℝ) 1 := by
  unfold eta
  split_ifs with h
  · have h1 := (div_le_one h).2 (c.EZpos_le_beta hx)
    have h2 := div_nonneg (c.EZpos_nonneg x) h.le
    constructor <;> linarith
  · simp

/-! ## (b) Nota 1 -/

/-- **`β = 0` se e só se `Z ≤ 0` quase certamente** (para `x ≥ 0`). Artigo: prova da Proposição
"Strong-feasibility endpoint". -/
theorem beta_eq_zero_iff_ae (hx : ∀ i, 0 ≤ x i) :
    c.beta x = 0 ↔ ∀ᵐ u ∂cubo (n + 1), c.Z x u ≤ 0 := by
  constructor
  · intro h
    simpa [h] using c.ae_Z_le_beta hx
  · intro h
    by_contra hne
    have hs : 0 < c.supZ x := by
      by_contra hs
      exact hne (max_eq_right (not_lt.1 hs))
    have hpos := cubo_pos (c.continuous_Z x) canto_mem (by rwa [Z_canto])
    rw [ae_iff] at h
    simp only [not_le] at h
    exact hpos.ne' h

/-- **`β = 0` se e só se a restrição vale para todos os dados da caixa** (viabilidade forte). -/
theorem beta_eq_zero_iff_forall (hx : ∀ i, 0 ≤ x i) :
    c.beta x = 0 ↔ ∀ d ∈ c.caixa, ∑ i, d.1 i * x i - d.2 ≤ 0 := by
  have h := c.isGreatest_supZ_caixa hx
  rw [beta, max_eq_right_iff]
  constructor
  · intro hs d hd
    exact (h.2 ⟨d, hd, rfl⟩).trans hs
  · intro hall
    obtain ⟨d, hd, he⟩ := h.1
    exact he ▸ hall d hd

/-- **Nota 1 se e só se `β = 0`.** Artigo: Proposição "Strong-feasibility endpoint". -/
theorem eta_eq_one_iff (hx : ∀ i, 0 ≤ x i) : c.eta x = 1 ↔ c.beta x = 0 := by
  constructor
  · intro h
    by_contra hne
    have hb : 0 < c.beta x := lt_of_le_of_ne (c.beta_nonneg x) (Ne.symm hne)
    rw [eta, ite_eq_left hb, sub_eq_self, div_eq_zero_iff, or_iff_left hne, EZpos,
      integral_eq_zero_iff_of_nonneg (f := fun u => max (c.Z x u) 0) (fun _ => le_max_right _ _)
        (c.integravel_Zpos x)] at h
    exact hne ((c.beta_eq_zero_iff_ae hx).2 (h.mono fun u hu => max_eq_right_iff.1 hu))
  · intro h
    simp [eta, h]

/-- **Nota 1 se e só se `Z ≤ 0` quase certamente.** -/
theorem eta_eq_one_iff_ae (hx : ∀ i, 0 ≤ x i) :
    c.eta x = 1 ↔ ∀ᵐ u ∂cubo (n + 1), c.Z x u ≤ 0 :=
  (c.eta_eq_one_iff hx).trans (c.beta_eq_zero_iff_ae hx)

/-! ## (c) Identidade da violação média -/

/-- `∫₀¹ P(Z > αβ) dα = E[Z⁺]/β`: o passo de Fubini que o Agda
(`formal/Hardness/MeanViolation.agda`) deixava de fora. -/
theorem integral_cauda (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) :
    ∫ α in (0 : ℝ)..1, (cubo (n + 1)).real {u | α * c.beta x < c.Z x u} = c.EZpos x / c.beta x := by
  have h1 : c.EZpos x = ∫ t in (0 : ℝ)..c.beta x, (cubo (n + 1)).real {u | t < c.Z x u} := by
    rw [EZpos, (c.integravel_Zpos x).integral_eq_integral_meas_lt
      (Filter.Eventually.of_forall fun _ => le_max_right _ _),
      intervalIntegral.integral_of_le hb.le]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := Ioc 0 (c.beta x)) Ioc_subset_Ioi_self]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      congr 1
      ext u
      simp [not_lt.2 ht.1.le]
    · rintro t ⟨ht0, ht⟩
      have htb : c.beta x < t := by
        by_contra h
        exact ht ⟨ht0, not_lt.1 h⟩
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      have := (c.ae_Z_le_beta hx)
      rw [ae_iff] at this
      refine measure_mono_null (fun u hu => ?_) this
      have hu' : t < max (c.Z x u) 0 := hu
      rcases lt_max_iff.1 hu' with h | h
      · exact not_le.2 (htb.trans h)
      · exact absurd h (not_lt.2 (le_of_lt ht0))
  have h2 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun t => (cubo (n + 1)).real {u | t < c.Z x u}) hb.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at h2
  rw [h2, h1]
  field_simp

/-- **Complementaridade no Lema `lem:mvi`**: a integral da distribuição e a da cauda somam 1. É o
enunciado `mvi` do Agda (`formal/Hardness/MeanViolation.agda`) aplicado à distribuição e à cauda de
`Z`, com a integral de Lebesgue. O do Agda é mais geral num ponto: vale para quaisquer duas funções
complementares, com a integral suposta. Vale para todo `x`, mas só para `x ≥ 0` o `beta` da fórmula
é o do artigo. -/
theorem complementaridade (x : Fin n → ℝ) :
    c.etaOrig x + ∫ α in (0 : ℝ)..1, (cubo (n + 1)).real {u | α * c.beta x < c.Z x u} = 1 := by
  have hF : IntervalIntegrable (fun α => (cubo (n + 1)).real {u | c.Z x u ≤ α * c.beta x})
      volume 0 1 := by
    refine Monotone.intervalIntegrable fun s t hst => measureReal_mono fun u hu => ?_
    exact le_trans hu (mul_le_mul_of_nonneg_right hst (c.beta_nonneg x))
  have hG : IntervalIntegrable (fun α => (cubo (n + 1)).real {u | α * c.beta x < c.Z x u})
      volume 0 1 := by
    refine Antitone.intervalIntegrable fun s t hst => measureReal_mono fun u hu => ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hst (c.beta_nonneg x)) hu
  rw [etaOrig, ← intervalIntegral.integral_add hF hG]
  have : ∀ α : ℝ, (cubo (n + 1)).real {u | c.Z x u ≤ α * c.beta x}
      + (cubo (n + 1)).real {u | α * c.beta x < c.Z x u} = 1 := by
    intro α
    have hm : MeasurableSet {u | c.Z x u ≤ α * c.beta x} :=
      measurableSet_le (c.continuous_Z x).measurable measurable_const
    have := probReal_add_probReal_compl (μ := cubo (n + 1)) hm
    simpa [compl_ofPred] using this
  simp [this]

/-- **Identidade da violação média** (Lema `lem:mvi`, parte (i)): se `β > 0`,
`∫₀¹ P(Z ≤ αβ) dα = 1 - E[Z⁺]/β`. Cobre uma linha; a parte do lema sobre a soma `S = Σ_j Z_j⁺` está
em `Agregada.lean`. -/
theorem violacao_media (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) :
    c.etaOrig x = 1 - c.EZpos x / c.beta x := by
  have h := c.complementaridade x
  rw [c.integral_cauda hx hb] at h
  linarith

/-- **A definição original do artigo coincide com `eta`** em todos os casos, inclusive `β = 0`
(Definição "Hardness"). -/
theorem etaOrig_eq_eta (hx : ∀ i, 0 ≤ x i) : c.etaOrig x = c.eta x := by
  unfold eta
  split_ifs with hb
  · exact c.violacao_media hx hb
  · have h0 : c.beta x = 0 := le_antisymm (not_lt.1 hb) (c.beta_nonneg x)
    have h1 : (cubo (n + 1)).real {u | c.Z x u ≤ 0} = 1 := by
      have h2 : cubo (n + 1) {u | c.Z x u ≤ 0} = 1 :=
        (ae_iff_prob_eq_one (measurableSet_le (c.continuous_Z x).measurable
          measurable_const).mem).1 ((c.beta_eq_zero_iff_ae hx).1 h0)
      simp [measureReal_def, h2]
    simp [etaOrig, h0, h1]

/-! ## (d) Invariância por escala -/

/-- A restrição com todos os dados multiplicados por `r > 0`. -/
def escala (r : ℝ) (hr : 0 < r) : Restricao n where
  lo i := r * c.lo i
  hi i := r * c.hi i
  bLo := r * c.bLo
  bHi := r * c.bHi
  lo_le_hi i := mul_le_mul_of_nonneg_left (c.lo_le_hi i) hr.le
  bLo_le_bHi := mul_le_mul_of_nonneg_left c.bLo_le_bHi hr.le

theorem Z_escala {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) (u) :
    (c.escala r hr).Z x u = r * c.Z x u := by
  simp only [Z, coef, rhs, escala, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem beta_escala {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    (c.escala r hr).beta x = r * c.beta x := by
  rw [beta, ← Z_canto, Z_escala, Z_canto, beta, mul_max_of_nonneg _ _ hr.le, mul_zero]

theorem EZpos_escala {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    (c.escala r hr).EZpos x = r * c.EZpos x := by
  rw [EZpos, EZpos, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Z_escala, mul_max_of_nonneg _ _ hr.le, mul_zero]

/-- **Escala positiva não muda a nota.** Artigo: Proposição "Scale invariance", parte (i). A
igualdade vale para todo `x`; com entradas negativas ela fala da extensão algébrica de `beta`, não
da nota do artigo. -/
theorem eta_escala {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) : (c.escala r hr).eta x = c.eta x := by
  simp only [eta, beta_escala, EZpos_escala, mul_pos_iff_of_pos_left hr,
    mul_div_mul_left _ _ hr.ne']

/-- Coeficientes divididos por `γ_i > 0`, para acompanhar a troca `x_i ↦ γ_i x_i`. -/
noncomputable def trocaUnidade (γ : Fin n → ℝ) (hγ : ∀ i, 0 < γ i) : Restricao n where
  lo i := c.lo i / γ i
  hi i := c.hi i / γ i
  bLo := c.bLo
  bHi := c.bHi
  lo_le_hi i := div_le_div_of_nonneg_right (c.lo_le_hi i) (hγ i).le
  bLo_le_bHi := c.bLo_le_bHi

theorem Z_trocaUnidade {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (x : Fin n → ℝ) :
    (c.trocaUnidade γ hγ).Z (fun i => γ i * x i) = c.Z x := by
  funext u
  simp only [Z, coef, rhs, trocaUnidade]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hγ i).ne'
  field_simp

/-- **Trocar a unidade das variáveis não muda a nota**: `x_i ↦ γ_i x_i` com `a_i ↦ a_i/γ_i`.
Artigo: Proposição "Scale invariance", parte (iii). -/
theorem eta_trocaUnidade {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (x : Fin n → ℝ) :
    (c.trocaUnidade γ hγ).eta (fun i => γ i * x i) = c.eta x := by
  simp only [eta, beta, EZpos, ← Z_canto, Z_trocaUnidade]

end Restricao

/-! ## Versão ponderada -/

section Ponderada

variable {m n : ℕ} (w : Pesos m) (cs : Fin m → Restricao n) {x : Fin n → ℝ}

/-- **Nota ponderada entre 0 e 1.** Artigo: Proposição "Boundedness". -/
theorem etaPond_mem_Icc (hx : ∀ i, 0 ≤ x i) : etaPond w cs x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (w.pos j).le ((cs j).eta_mem_Icc hx).1
  · rw [← w.soma]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (w.pos j).le ((cs j).eta_mem_Icc hx).2

/-- **Nota ponderada 1 se e só se toda restrição tem `β = 0`.** -/
theorem etaPond_eq_one_iff (hx : ∀ i, 0 ≤ x i) :
    etaPond w cs x = 1 ↔ ∀ j, (cs j).beta x = 0 := by
  have h1 : etaPond w cs x = 1 ↔ ∑ j, w.peso j * (1 - (cs j).eta x) = 0 := by
    have : ∑ j, w.peso j * (1 - (cs j).eta x) = 1 - etaPond w cs x := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, w.soma, etaPond]
    rw [this, sub_eq_zero, eq_comm]
  rw [h1, Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (w.pos j).le (sub_nonneg.2 ((cs j).eta_mem_Icc hx).2)]
  refine ⟨fun h j => ?_, fun h j _ => ?_⟩
  · rw [← (cs j).eta_eq_one_iff hx]
    have := (mul_eq_zero.1 (h j (Finset.mem_univ j))).resolve_left (w.pos j).ne'
    linarith
  · rw [((cs j).eta_eq_one_iff hx).2 (h j), sub_self, mul_zero]

/-- **Nota ponderada 1 se e só se, para cada linha `j`, `Z_j ≤ 0` quase certamente.**
O "quase certamente" é na lei de cada linha; nenhuma lei conjunta das linhas é
usada nem construída. -/
theorem etaPond_eq_one_iff_ae (hx : ∀ i, 0 ≤ x i) :
    etaPond w cs x = 1 ↔ ∀ j, ∀ᵐ u ∂cubo (n + 1), (cs j).Z x u ≤ 0 :=
  (etaPond_eq_one_iff w cs hx).trans (forall_congr' fun j => (cs j).beta_eq_zero_iff_ae hx)

/-- **Nota ponderada 1 se e só se `x` é fortemente viável**: toda restrição vale para todos os
dados das caixas. É a primeira metade da Proposição "Strong-feasibility endpoint",
parte (i); as partes (ii) e (iii) estão em `Hardness/AxiomasRestricao.lean`. -/
theorem etaPond_eq_one_iff_forall (hx : ∀ i, 0 ≤ x i) :
    etaPond w cs x = 1 ↔ ∀ j, ∀ d ∈ (cs j).caixa, ∑ i, d.1 i * x i - d.2 ≤ 0 :=
  (etaPond_eq_one_iff w cs hx).trans (forall_congr' fun j => (cs j).beta_eq_zero_iff_forall hx)

/-- **Forma ponderada da identidade da violação média**: `Σ_j p_j ∫₀¹ P(Z_j ≤ αβ_j) dα = η`. Não é a
identidade da soma `S = Σ_j Z_j⁺` (nota agregada). -/
theorem etaPond_eq_original (hx : ∀ i, 0 ≤ x i) :
    ∑ j, w.peso j * (cs j).etaOrig x = etaPond w cs x :=
  Finset.sum_congr rfl fun j _ => by rw [(cs j).etaOrig_eq_eta hx]

/-- **Escalas positivas independentes por restrição não mudam a nota ponderada.** -/
theorem etaPond_escala {r : Fin m → ℝ} (hr : ∀ j, 0 < r j) (x : Fin n → ℝ) :
    etaPond w (fun j => (cs j).escala (r j) (hr j)) x = etaPond w cs x :=
  Finset.sum_congr rfl fun j _ => by rw [(cs j).eta_escala]

end Ponderada

end Hardness
