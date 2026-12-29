/-
# A nota agregada

Fonte: `docs/Study_of_hardness/main.tex`: definição na eq. `eq:etaagg`, identidade no Lema
`lem:mvi`, parte (ii), limites em `prop:bounded`, nota 1 em `prop:recovery` e escala em
`prop:affine`.

`S = Σ_j Z_j⁺` soma as violações de `m` linhas e `B = Σ_j β_j` soma os piores casos. A nota agregada
é `(1/B) ∫₀ᴮ P(S ≤ t) dt`, e vale 1 quando `B = 0`.

**Dependência entre linhas.** Cada linha `j` recebe os seus dados por `U j : Ω → [0,1]^(n+1)`, e a
única hipótese é que cada `U j`, sozinha, tenha a lei uniforme do cubo (`MeasurePreserving`). Nada
se supõe sobre a lei conjunta: linhas independentes (`identidade_independente`), linhas com os
mesmos dados (`identidade_mesmos_dados`) e qualquer caso intermediário entram.
-/
import Hardness.LeisCorpoPiso
import Hardness.ConvexMedia
import Hardness.ChanceJusta
import Hardness.CotaInferior

open MeasureTheory ProbabilityTheory Set

namespace Hardness

namespace Agregada

variable {m n : ℕ} (cs : Fin m → Restricao n)

/-- Soma dos piores casos, `B = Σ_j β_j`. -/
noncomputable def B (x : Fin n → ℝ) : ℝ := ∑ j, (cs j).beta x

/-- Soma das violações médias, `Σ_j E[Z_j⁺]`. -/
noncomputable def E (x : Fin n → ℝ) : ℝ := ∑ j, (cs j).EZpos x

/-- Nota agregada pela fórmula do Lema `lem:mvi`, parte (ii): `1 - Σ E[Z_j⁺] / Σ β_j`, e 1 se
`B = 0`. -/
noncomputable def etaAgg (x : Fin n → ℝ) : ℝ := if 0 < B cs x then 1 - E cs x / B cs x else 1

/-- Violação total `S = Σ_j Z_j⁺`, com os dados da linha `j` dados por `U j`. -/
noncomputable def S {Ω : Type*} (U : Fin m → Ω → Fin (n + 1) → ℝ) (x : Fin n → ℝ) (ω : Ω) : ℝ :=
  ∑ j, max ((cs j).Z x (U j ω)) 0

/-- Nota agregada pela definição, `(1/B) ∫₀ᴮ P(S ≤ t) dt`, e 1 se `B = 0`. -/
noncomputable def etaAggOrig {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Fin m → Ω → Fin (n + 1) → ℝ) (x : Fin n → ℝ) : ℝ :=
  if 0 < B cs x then 1 / B cs x * ∫ t in (0 : ℝ)..B cs x, μ.real {ω | S cs U x ω ≤ t} else 1

theorem B_nonneg (x : Fin n → ℝ) : 0 ≤ B cs x := Finset.sum_nonneg fun j _ => (cs j).beta_nonneg x

theorem E_nonneg (x : Fin n → ℝ) : 0 ≤ E cs x := Finset.sum_nonneg fun j _ => (cs j).EZpos_nonneg x

theorem E_le_B {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : E cs x ≤ B cs x :=
  Finset.sum_le_sum fun j _ => (cs j).EZpos_le_beta hx

theorem B_eq_zero_iff (x : Fin n → ℝ) : B cs x = 0 ↔ ∀ j, (cs j).beta x = 0 := by
  rw [B, Finset.sum_eq_zero_iff_of_nonneg fun j _ => (cs j).beta_nonneg x]
  simp

/-- `η_agg ≥ τ` equivale a `Σ E[Z_j⁺] ≤ (1-τ) B`, inclusive em `B = 0`. -/
theorem le_etaAgg_iff {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : τ ≤ 1) :
    τ ≤ etaAgg cs x ↔ E cs x ≤ (1 - τ) * B cs x := by
  unfold etaAgg
  split_ifs with hb
  · rw [le_sub_comm, div_le_iff₀ hb]
  · have h0 : B cs x = 0 := le_antisymm (not_lt.1 hb) (B_nonneg cs x)
    have h1 := E_le_B cs hx
    rw [h0] at h1 ⊢
    simp [hτ, h1]

/-! ## 1. A definição por integral e a fórmula -/

section Identidade

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Fin m → Ω → Fin (n + 1) → ℝ}

omit [MeasurableSpace Ω] in
theorem S_nonneg (x : Fin n → ℝ) (ω : Ω) : 0 ≤ S cs U x ω :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem mensuravel_S (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) (x : Fin n → ℝ) :
    Measurable (S cs U x) :=
  Finset.measurable_fun_sum _ fun j _ =>
    (((cs j).continuous_Z x).measurable.comp (hU j).measurable).max measurable_const

/-- `S ≤ B` quase certamente, qualquer que seja a dependência entre linhas. -/
theorem S_le_B (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : ∀ᵐ ω ∂μ, S cs U x ω ≤ B cs x := by
  have h : ∀ j, ∀ᵐ ω ∂μ, (cs j).Z x (U j ω) ≤ (cs j).beta x := fun j =>
    (hU j).quasiMeasurePreserving.ae ((cs j).ae_Z_le_beta hx)
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact Finset.sum_le_sum fun j _ => max_le (hω j) ((cs j).beta_nonneg x)

theorem integravel_linha (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) (x : Fin n → ℝ)
    (j : Fin m) : Integrable (fun ω => max ((cs j).Z x (U j ω)) 0) μ :=
  (hU j).integrable_comp_of_integrable ((cs j).integravel_Zpos x)

theorem integravel_S (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) (x : Fin n → ℝ) :
    Integrable (S cs U x) μ := integrable_finsetSum _ fun j _ => integravel_linha cs hU x j

/-- `E[S] = Σ_j E[Z_j⁺]`, sem independência entre linhas. -/
theorem media_S (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) (x : Fin n → ℝ) :
    ∫ ω, S cs U x ω ∂μ = E cs x := by
  unfold S E
  rw [integral_finsetSum _ fun j _ => integravel_linha cs hU x j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : Continuous fun u => max ((cs j).Z x u) 0 := by fun_prop
  rw [Restricao.EZpos, ← (hU j).map_eq,
    integral_map (hU j).measurable.aemeasurable hm.aestronglyMeasurable]

/-- **1a. `∫₀¹ P(S ≤ αB) dα = 1 - Σ E[Z_j⁺] / Σ β_j`, com o caso `B = 0` incluído.**

É o Lema da violação média aplicado à soma. Escrita com `α ∈ [0,1]`, a definição
não precisa tratar `B = 0` à parte: ali `S = 0` quase certamente e a integral já dá 1. Vale para
qualquer dependência entre as linhas e `x ≥ 0`. Com linhas dependentes, `B` pode
não ser o supremo essencial de `S`; a prova só usa `S ≤ B`. -/
theorem identidade_alfa [IsProbabilityMeasure μ]
    (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∫ α in (0 : ℝ)..1, μ.real {ω | S cs U x ω ≤ α * B cs x} = etaAgg cs x := by
  unfold etaAgg
  split_ifs with hb
  · have hm := mensuravel_S cs hU x
    have h1 := Leis.media_parte_var (μ := μ) hm
      (Filter.Eventually.of_forall fun ω => S_nonneg cs x ω) hb
    have h2 : ∫ ω, max (B cs x - S cs U x ω) 0 ∂μ = B cs x - E cs x := by
      rw [integral_congr_ae ((S_le_B cs hU hx).mono fun ω hω => max_eq_left (sub_nonneg.2 hω)),
        integral_sub (integrable_const _) (integravel_S cs hU x), media_S cs hU x]
      simp
    rw [h2] at h1
    rw [one_sub_div hb.ne', h1, mul_div_cancel_left₀ _ hb.ne']
  · have h0 : B cs x = 0 := le_antisymm (not_lt.1 hb) (B_nonneg cs x)
    have hS := S_le_B cs hU hx
    have h1 : ∀ α : ℝ, μ.real {ω | S cs U x ω ≤ α * B cs x} = 1 := fun α => by
      rw [h0, mul_zero]
      rw [h0] at hS
      have : {ω | S cs U x ω ≤ 0} =ᵐ[μ] univ := Filter.eventuallyEqSet_univ.2 hS
      rw [measureReal_congr this, probReal_univ]
    simp [h1]

/-- **1b. A definição do artigo é a fórmula**: `(1/B) ∫₀ᴮ F_S(t) dt = 1 - Σ E[Z_j⁺] / Σ β_j`
(eq. `eq:etaagg`), e as duas valem 1 em `B = 0`. Vale para qualquer
dependência entre as linhas; por isso a nota agregada só depende da lei de cada linha. -/
theorem identidade [IsProbabilityMeasure μ]
    (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    etaAggOrig cs μ U x = etaAgg cs x := by
  rw [← identidade_alfa cs hU hx, etaAggOrig]
  split_ifs with hb
  · rw [intervalIntegral.integral_comp_mul_right (fun t => μ.real {ω | S cs U x ω ≤ t}) hb.ne']
    simp
  · rw [identidade_alfa cs hU hx, etaAgg, ite_eq_right hb]

end Identidade

/-- **O modelo do artigo**, linhas independentes: lei produto. -/
theorem identidade_independente {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    etaAggOrig cs (Measure.pi fun _ : Fin m => cubo (n + 1)) (fun j ω => ω j) x = etaAgg cs x :=
  identidade cs (fun j => measurePreserving_eval (fun _ : Fin m => cubo (n + 1)) j) hx

/-- **O outro extremo**: todas as linhas usam os mesmos sorteios. A nota é a mesma. -/
theorem identidade_mesmos_dados {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    etaAggOrig cs (cubo (n + 1)) (fun _ ω => ω) x = etaAgg cs x :=
  identidade cs (fun _ => MeasurePreserving.id _) hx

/-! ## 2. Limites, nota 1 e escala -/

/-- **2a. Nota agregada entre 0 e 1** (Proposição "Boundedness"). -/
theorem etaAgg_mem_Icc {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : etaAgg cs x ∈ Icc (0 : ℝ) 1 := by
  unfold etaAgg
  split_ifs with hb
  · have h1 := (div_le_one hb).2 (E_le_B cs hx)
    have h2 := div_nonneg (E_nonneg cs x) hb.le
    constructor <;> linarith
  · simp

/-- Nota agregada 1 se e só se todo pior caso é zero. -/
theorem etaAgg_eq_one_iff {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    etaAgg cs x = 1 ↔ ∀ j, (cs j).beta x = 0 := by
  rw [← B_eq_zero_iff]
  constructor
  · intro h
    have h1 := (le_etaAgg_iff cs hx le_rfl).1 h.ge
    rw [sub_self, zero_mul] at h1
    have h2 : E cs x = 0 := le_antisymm h1 (E_nonneg cs x)
    rw [E, Finset.sum_eq_zero_iff_of_nonneg fun j _ => (cs j).EZpos_nonneg x] at h2
    rw [B_eq_zero_iff]
    intro j
    rw [Restricao.beta, max_eq_right_iff]
    exact ((cs j).EZpos_eq_zero_iff hx).1 (h2 j (Finset.mem_univ j))
  · intro h
    simp [etaAgg, h]

/-- **2b. Nota agregada 1 se e só se `x` é fortemente viável**: toda linha vale para todos os dados
da sua caixa. É a segunda metade de `prop:recovery`, parte (i). -/
theorem etaAgg_eq_one_iff_forall {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    etaAgg cs x = 1 ↔ ∀ j, ∀ d ∈ (cs j).caixa, ∑ i, d.1 i * x i - d.2 ≤ 0 :=
  (etaAgg_eq_one_iff cs hx).trans (forall_congr' fun j => (cs j).beta_eq_zero_iff_forall hx)

/-- **2c. Uma escala comum a todas as linhas não muda a nota agregada**. -/
theorem etaAgg_escala {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    etaAgg (fun j => (cs j).escala r hr) x = etaAgg cs x := by
  have h1 : B (fun j => (cs j).escala r hr) x = r * B cs x := by
    simp only [B, Restricao.beta_escala, Finset.mul_sum]
  have h2 : E (fun j => (cs j).escala r hr) x = r * E cs x := by
    simp only [E, Restricao.EZpos_escala, Finset.mul_sum]
  simp only [etaAgg, h1, h2, mul_pos_iff_of_pos_left hr, mul_div_mul_left _ _ hr.ne']

/-! ## 3. Convexidade -/

/-- Com uma linha só, a agregada é a nota da linha. -/
theorem etaAgg_uma (c : Restricao n) (x : Fin n → ℝ) : etaAgg (fun _ : Fin 1 => c) x = c.eta x := by
  simp [etaAgg, B, E, Restricao.eta]

/-- **3a. Com uma linha, o conjunto de nota mínima é convexo.** -/
theorem convexa_uma (c : Restricao n) (τ : ℝ) :
    Convex ℝ {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ etaAgg (fun _ : Fin 1 => c) x} := by
  simp only [etaAgg_uma]
  exact c.convex_superNivel τ

/-- **3b. O que se salva com `m` linhas**: entre os planos em que toda linha tem pior caso
`sup Z_j ≥ 0`, o conjunto de nota agregada mínima é convexo, para todo `τ` real. Ali `B` é afim. A
convexidade só se perde quando alguma linha entra na folga ou sai dela. -/
theorem convexa_expostas (τ : ℝ) :
    Convex ℝ {x : Fin n → ℝ | ((∀ i, 0 ≤ x i) ∧ ∀ j, 0 ≤ (cs j).supZ x) ∧ τ ≤ etaAgg cs x} := by
  rintro x ⟨⟨hx, hxs⟩, hxτ⟩ y ⟨⟨hy, hys⟩, hyτ⟩ a b ha hb hab
  have hτ : τ ≤ 1 := hxτ.trans (etaAgg_mem_Icc cs hx).2
  have hz := convex_ortante n hx hy ha hb hab
  have hzs : ∀ j, 0 ≤ (cs j).supZ (a • x + b • y) := fun j => by
    rw [(cs j).supZ_comb x y hab]
    exact add_nonneg (mul_nonneg ha (hxs j)) (mul_nonneg hb (hys j))
  refine ⟨⟨hz, hzs⟩, ?_⟩
  rw [le_etaAgg_iff cs hx hτ] at hxτ
  rw [le_etaAgg_iff cs hy hτ] at hyτ
  rw [le_etaAgg_iff cs hz hτ]
  have hB : B cs (a • x + b • y) = a * B cs x + b * B cs y := by
    simp only [B, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Restricao.beta, Restricao.beta, Restricao.beta, max_eq_left (hzs j), max_eq_left (hxs j),
      max_eq_left (hys j), (cs j).supZ_comb x y hab]
  have hE : E cs (a • x + b • y) ≤ a * E cs x + b * E cs y := by
    simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (cs j).convexOn_EZpos.2 (mem_univ x) (mem_univ y) ha hb hab
  rw [hB]
  nlinarith [mul_le_mul_of_nonneg_left hxτ ha, mul_le_mul_of_nonneg_left hyτ hb]

/-! ## 4. A nota agregada e a chance de alguma linha falhar -/

section Falha

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Fin m → Ω → Fin (n + 1) → ℝ}

/-- **4a. Piso: `1 - η_agg ≤ P(alguma linha falha)`**, para qualquer dependência entre as linhas e
`x ≥ 0`. -/
theorem piso_agregada (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 1 - etaAgg cs x ≤ μ.real {ω | ∃ j, 0 < (cs j).Z x (U j ω)} := by
  unfold etaAgg
  split_ifs with hb
  swap
  · simp
  have hA : MeasurableSet {ω | ∃ j, 0 < (cs j).Z x (U j ω)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      (((cs j).continuous_Z x).measurable.comp (hU j).measurable)
  have h : ∫ ω, S cs U x ω ∂μ
      ≤ ∫ ω, {ω | ∃ j, 0 < (cs j).Z x (U j ω)}.indicator (fun _ => B cs x) ω ∂μ := by
    refine integral_mono_ae (integravel_S cs hU x) ((integrable_const _).indicator hA) ?_
    filter_upwards [S_le_B cs hU hx] with ω hω
    by_cases hj : ∃ j, 0 < (cs j).Z x (U j ω)
    · rw [indicator_of_mem (by exact hj)]; exact hω
    · rw [indicator_of_notMem (by exact hj)]
      push Not at hj
      exact (Finset.sum_eq_zero fun j _ => max_eq_right (hj j)).le
  rw [media_S cs hU x, integral_indicator_const _ hA, smul_eq_mul] at h
  rw [sub_sub_cancel]
  exact (div_le_iff₀ hb).2 h

omit [IsProbabilityMeasure μ] in
/-- **4b. Teto com a escala das linhas à vista.** Se `K_j + 1 ≤ L β_j` em toda linha exposta, então
`P(alguma linha falha) ≤ L B (1 - η_agg)`. Vale para qualquer dependência entre as linhas. O fator
`L B` cresce quando uma linha tem `β_j` pequeno perto de `B`; `teto_agregada_falso` mostra que isso
não se evita. -/
theorem teto_agregada (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) {L : ℝ} (hL : ∀ j, 0 < (cs j).beta x → (cs j).K x + 1 ≤ L * (cs j).beta x) :
    μ.real {ω | ∃ j, 0 < (cs j).Z x (U j ω)} ≤ L * B cs x * (1 - etaAgg cs x) := by
  have h1 : μ.real {ω | ∃ j, 0 < (cs j).Z x (U j ω)} ≤ ∑ j, (cs j).p x := by
    simp only [ofPred_exists]
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    have hm : MeasurableSet {u | 0 < (cs j).Z x u} :=
      measurableSet_lt measurable_const ((cs j).continuous_Z x).measurable
    exact congrArg ENNReal.toReal ((hU j).measure_preimage hm.nullMeasurableSet)
  have h2 : ∀ j, (cs j).p x ≤ L * (cs j).EZpos x := fun j => by
    have h := (cs j).p_le_K hx
    by_cases hb : 0 < (cs j).beta x
    · rw [Restricao.eta, ite_eq_left hb, sub_sub_cancel] at h
      refine h.trans ?_
      have h3 := mul_le_mul_of_nonneg_right (hL j hb)
        (div_nonneg ((cs j).EZpos_nonneg x) hb.le)
      refine h3.trans (le_of_eq ?_)
      field_simp
    · rw [Restricao.eta, ite_eq_right hb, sub_self, mul_zero] at h
      have h0 : (cs j).beta x = 0 := le_antisymm (not_lt.1 hb) ((cs j).beta_nonneg x)
      have h3 := (cs j).EZpos_le_beta hx
      have h4 : (cs j).EZpos x = 0 := le_antisymm (h3.trans h0.le) ((cs j).EZpos_nonneg x)
      rwa [h4, mul_zero]
  have h3 : B cs x * (1 - etaAgg cs x) = E cs x := by
    unfold etaAgg
    split_ifs with hb
    · field_simp; ring
    · have h0 : B cs x = 0 := le_antisymm (not_lt.1 hb) (B_nonneg cs x)
      have h4 := E_le_B cs hx
      have h5 := E_nonneg cs x
      rw [h0] at h4 ⊢
      linarith
  rw [mul_assoc, h3, E, Finset.mul_sum]
  exact h1.trans (Finset.sum_le_sum fun j _ => h2 j)

end Falha

end Agregada

end Hardness
