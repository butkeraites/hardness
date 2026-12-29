/-
# Nota robusta à distribuição (DR) de uma restrição

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`,
Teorema `thm:eta-dr`, para uma restrição.
A medida de referência `P` é trocada por qualquer `Q` com densidade `w = dQ/dP` entre `0` e `κ`,
`κ ≥ 1`. A lei da largura, os cortes DR e o custo `Θ(2^K)`, que o artigo traz em
observações, não estão aqui.
-/
import Hardness.ConvexExemplos
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory Set Filter Topology

namespace Hardness

/-! ## CVaR numa medida de probabilidade qualquer -/

namespace DR

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Densidades admissíveis: mensuráveis, entre `0` e `κ`, de média `1`. -/
def dens (κ : ℝ) : Set (Ω → ℝ) := {w | Measurable w ∧ (∀ u, w u ∈ Icc 0 κ) ∧ ∫ u, w u ∂μ = 1}

variable {μ} {κ : ℝ} {Y : Ω → ℝ}

theorem um_mem_dens (hκ : 1 ≤ κ) : (fun _ => 1) ∈ dens μ κ :=
  ⟨measurable_const, fun _ => ⟨zero_le_one, hκ⟩, by simp⟩

theorem integravel_dens {w : Ω → ℝ} (hw : w ∈ dens μ κ) : Integrable w μ :=
  Integrable.of_bound hw.1.aestronglyMeasurable κ (Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (hw.2.1 u).1]; exact (hw.2.1 u).2)

omit [IsProbabilityMeasure μ] in
theorem integravel_mul {w : Ω → ℝ} (hw : w ∈ dens μ κ) (hY : Integrable Y μ) :
    Integrable (fun u => w u * Y u) μ :=
  hY.bdd_mul (c := κ) hw.1.aestronglyMeasurable (Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (hw.2.1 u).1]; exact (hw.2.1 u).2)

/-- **As densidades são o mesmo que as medidas `Q` do artigo**: os valores `E_Q[Y]` com `Q` medida
de probabilidade e `Q ≤ κ P` (que é `Q ≪ P` com `dQ/dP ≤ κ`) são os valores `E[wY]` com `w` em
`dens`. -/
theorem medidas_eq (hκ : 0 ≤ κ) (Y : Ω → ℝ) :
    {r | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≤ ENNReal.ofReal κ • μ ∧ r = ∫ u, Y u ∂Q}
      = (fun w : Ω → ℝ => ∫ u, w u * Y u ∂μ) '' dens μ κ := by
  ext r
  constructor
  · rintro ⟨Q, hQ, hle, rfl⟩
    have hac : Q ≪ μ := Measure.absolutelyContinuous_of_le_smul hle
    have hae : Q.rnDeriv μ ≤ᵐ[μ] fun _ => ENNReal.ofReal κ := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv Q μ)
        fun s _ _ => ?_
      rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
      exact hle s
    have hw : (fun u => min (Q.rnDeriv μ u).toReal κ) =ᵐ[μ] fun u => (Q.rnDeriv μ u).toReal := by
      filter_upwards [hae] with u hu
      exact min_eq_left (ENNReal.toReal_le_of_le_ofReal hκ hu)
    refine ⟨fun u => min (Q.rnDeriv μ u).toReal κ,
      ⟨(Measure.measurable_rnDeriv Q μ).ennreal_toReal.min measurable_const,
        fun u => ⟨le_min ENNReal.toReal_nonneg hκ, min_le_right _ _⟩, ?_⟩, ?_⟩
    · rw [integral_congr_ae hw, Measure.integral_toReal_rnDeriv hac, probReal_univ]
    · simp only
      rw [← integral_rnDeriv_smul hac]
      refine integral_congr_ae (hw.mono fun u hu => ?_)
      simp only at hu
      simp only [hu, smul_eq_mul]
  · rintro ⟨w, hw, rfl⟩
    have hm : Measurable fun u => ENNReal.ofReal (w u) := hw.1.ennreal_ofReal
    refine ⟨μ.withDensity fun u => ENNReal.ofReal (w u), ⟨?_⟩, ?_, ?_⟩
    · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integravel_dens hw)
          (Eventually.of_forall fun u => (hw.2.1 u).1), hw.2.2, ENNReal.ofReal_one]
    · rw [← withDensity_const]
      exact withDensity_mono (Eventually.of_forall fun u => ENNReal.ofReal_le_ofReal (hw.2.1 u).2)
    · rw [integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun u => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [ENNReal.toReal_ofReal (hw.2.1 u).1, smul_eq_mul]

/-- Lado fácil da dualidade: `E[wY] ≤ q + κ E[(Y-q)⁺]` para toda densidade `w` e todo `q`. -/
theorem cota_dual {w : Ω → ℝ} (hw : w ∈ dens μ κ) (hY : Integrable Y μ) (q : ℝ) :
    ∫ u, w u * Y u ∂μ ≤ q + κ * ∫ u, max (Y u - q) 0 ∂μ := by
  have hi : Integrable (fun u => max (Y u - q) 0) μ := (hY.sub (integrable_const q)).pos_part
  have h1 : ∫ u, w u * Y u ∂μ ≤ ∫ u, (w u * q + κ * max (Y u - q) 0) ∂μ := by
    refine integral_mono (integravel_mul hw hY)
      (((integravel_dens hw).mul_const q).add (hi.const_mul κ)) fun u => ?_
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (Y u - q) 0) (hw.2.1 u).1
    have h3 := mul_le_mul_of_nonneg_right (hw.2.1 u).2 (le_max_right (Y u - q) 0)
    simp only
    linarith
  rw [integral_add ((integravel_dens hw).mul_const q) (hi.const_mul κ), integral_mul_const,
    integral_const_mul, hw.2.2, one_mul] at h1
  exact h1

/-- Existe um quantil de ordem `1 - 1/κ` em `[0, B]`: `P(Y > q) ≤ 1/κ ≤ P(Y ≥ q)`. -/
theorem existe_quantil (hκ : 1 ≤ κ) (hYm : Measurable Y) (hY0 : ∀ u, 0 ≤ Y u) {B : ℝ} (hB : 0 ≤ B)
    (hYB : ∀ᵐ u ∂μ, Y u ≤ B) :
    ∃ q ∈ Icc 0 B, μ.real {u | q < Y u} ≤ 1 / κ ∧ 1 / κ ≤ μ.real {u | q ≤ Y u} := by
  have hκ0 : 0 < κ := by linarith
  have hκ' : 0 ≤ 1 / κ := by positivity
  let S : Set ℝ := {t | 0 ≤ t ∧ μ.real {u | t < Y u} ≤ 1 / κ}
  have hBS : B ∈ S := by
    refine ⟨hB, ?_⟩
    have : μ {u | B < Y u} = 0 := by
      rw [ae_iff] at hYB; simpa only [not_le] using hYB
    rw [measureReal_def, this]; simpa using hκ'
  have hbd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hq0 : 0 ≤ sInf S := le_csInf ⟨B, hBS⟩ fun t ht => ht.1
  refine ⟨sInf S, ⟨hq0, csInf_le hbd hBS⟩, ?_, ?_⟩
  · have e : {u | sInf S < Y u} = ⋃ k : ℕ, {u | sInf S + 1 / ((k : ℝ) + 1) < Y u} := by
      ext u
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone fun k : ℕ => {u | sInf S + 1 / ((k : ℝ) + 1) < Y u} := by
      intro k l hkl u hu
      have h1 : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl)
      have h2 : sInf S + 1 / ((k : ℝ) + 1) < Y u := hu
      show sInf S + 1 / ((l : ℝ) + 1) < Y u
      linarith
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hκ' ?_
    rw [e, hmono.measure_iUnion]
    refine iSup_le fun k => ?_
    obtain ⟨t, htS, ht⟩ := exists_lt_of_csInf_lt ⟨B, hBS⟩
      (show sInf S < sInf S + 1 / ((k : ℝ) + 1) by
        have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        linarith)
    have hsub : {u | sInf S + 1 / ((k : ℝ) + 1) < Y u} ⊆ {u | t < Y u} :=
      fun u hu => ht.trans hu
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal htS.2
  · rcases hq0.lt_or_eq with hpos | hz
    · have e : {u | sInf S ≤ Y u} = ⋂ k : ℕ, {u | sInf S - sInf S * (1 / ((k : ℝ) + 1)) < Y u} := by
        ext u
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · intro h k
          have : 0 < sInf S * (1 / ((k : ℝ) + 1)) := by positivity
          linarith
        · intro h
          by_contra hc
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 (not_le.1 hc)) hpos)
          rw [lt_div_iff₀ hpos] at hk
          have := h k
          linarith
      have hanti : Antitone fun k : ℕ => {u | sInf S - sInf S * (1 / ((k : ℝ) + 1)) < Y u} := by
        intro k l hkl u hu
        have h1 : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl)
        have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
        have h3 : sInf S - sInf S * (1 / ((l : ℝ) + 1)) < Y u := hu
        show sInf S - sInf S * (1 / ((k : ℝ) + 1)) < Y u
        linarith
      rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), e,
        hanti.measure_iInter (fun k => (measurableSet_lt measurable_const hYm).nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩]
      refine le_iInf fun k => ?_
      rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      by_contra hc
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have h2 : 0 < sInf S * (1 / ((k : ℝ) + 1)) := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 hpos.le
      have : sInf S - sInf S * (1 / ((k : ℝ) + 1)) ∈ S := ⟨by linarith, (not_le.1 hc).le⟩
      linarith [csInf_le hbd this]
    · rw [← hz]
      have : {u | 0 ≤ Y u} = univ := eq_univ_of_forall hY0
      rw [this, probReal_univ, div_le_one hκ0]
      exact hκ

/-- Lado difícil: no quantil, a densidade `κ 1{Y > q} + γ 1{Y = q}` atinge a cota. -/
theorem atinge_dual (hκ : 1 ≤ κ) (hYm : Measurable Y) (hY : Integrable Y μ) {q : ℝ}
    (h1 : μ.real {u | q < Y u} ≤ 1 / κ) (h2 : 1 / κ ≤ μ.real {u | q ≤ Y u}) :
    ∃ w ∈ dens μ κ, ∫ u, w u * Y u ∂μ = q + κ * ∫ u, max (Y u - q) 0 ∂μ := by
  have hκ0 : 0 < κ := by linarith
  have m1 : MeasurableSet {u | q < Y u} := measurableSet_lt measurable_const hYm
  have m0 : MeasurableSet {u | Y u = q} := hYm (measurableSet_singleton q)
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = μ.real {u | q < Y u} := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = μ.real {u | Y u = q} := ⟨_, rfl⟩
  have hsum : μ.real {u | q ≤ Y u} = P1 + P0 := by
    rw [hP1, hP0, ← measureReal_union (by
      rw [disjoint_left]; intro u hu hu'
      exact (ne_of_gt (hu : q < Y u)) hu') m0]
    congr 1
    ext u
    simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq, eq_comm]
  rw [hsum] at h2
  rw [← hP1] at h1
  rw [le_div_iff₀ hκ0] at h1
  rw [div_le_iff₀ hκ0] at h2
  have hP00 : 0 ≤ P0 := hP0 ▸ measureReal_nonneg
  obtain ⟨γ, hγ0, hγκ, hγ⟩ : ∃ γ, 0 ≤ γ ∧ γ ≤ κ ∧ κ * P1 + γ * P0 = 1 := by
    rcases hP00.lt_or_eq with hp | hp
    · refine ⟨(1 - κ * P1) / P0, div_nonneg (by linarith) hp.le, ?_, ?_⟩
      · rw [div_le_iff₀ hp]; linarith
      · field_simp; ring
    · exact ⟨0, le_rfl, hκ0.le, by rw [← hp] at h2 ⊢; linarith⟩
  let w : Ω → ℝ := fun u => {u | q < Y u}.indicator (fun _ => κ) u +
    {u | Y u = q}.indicator (fun _ => γ) u
  have hw1 : ∀ u, q < Y u → w u = κ := fun u hu => by simp [w, hu, ne_of_gt hu]
  have hw0 : ∀ u, Y u = q → w u = γ := fun u hu => by simp [w, hu]
  have hwn : ∀ u, Y u < q → w u = 0 := fun u hu => by simp [w, ne_of_lt hu, hu.le]
  have hwd : w ∈ dens μ κ := by
    refine ⟨(measurable_const.indicator m1).add (measurable_const.indicator m0), fun u => ?_, ?_⟩
    · rcases lt_trichotomy (Y u) q with h | h | h
      · rw [hwn u h]; exact ⟨le_rfl, hκ0.le⟩
      · rw [hw0 u h]; exact ⟨hγ0, hγκ⟩
      · rw [hw1 u h]; exact ⟨hκ0.le, le_rfl⟩
    · simp only [w]
      rw [integral_add ((integrable_const κ).indicator m1) ((integrable_const γ).indicator m0),
        integral_indicator_const _ m1, integral_indicator_const _ m0, ← hP1, ← hP0]
      simp only [smul_eq_mul]
      linarith
  refine ⟨w, hwd, ?_⟩
  have hi : Integrable (fun u => max (Y u - q) 0) μ := (hY.sub (integrable_const q)).pos_part
  have e : ∀ u, w u * Y u = w u * q + κ * max (Y u - q) 0 := by
    intro u
    rcases lt_trichotomy (Y u) q with h | h | h
    · rw [hwn u h, max_eq_right (by linarith)]; ring
    · rw [h, sub_self, max_self]; ring
    · rw [hw1 u h, max_eq_left (by linarith)]; ring
  simp only [e]
  rw [integral_add ((integravel_dens hwd).mul_const q) (hi.const_mul κ), integral_mul_const,
    integral_const_mul, hwd.2.2, one_mul]

end DR

namespace Restricao

open DR

variable {n : ℕ} (c : Restricao n) (κ : ℝ)

/-! ## Definição -/

/-- `φ^κ(x) = sup_Q E_Q[Z(x)⁺]`, com `Q` dada pela densidade `w`. -/
noncomputable def phiDR (x : Fin n → ℝ) : ℝ :=
  sSup ((fun w : (Fin (n + 1) → ℝ) → ℝ => ∫ u, w u * max (c.Z x u) 0 ∂cubo (n + 1)) ''
    dens (cubo (n + 1)) κ)

/-- Nota robusta à distribuição: `1 - φ^κ/β` se `β > 0`, e `1` se `β = 0`. -/
noncomputable def etaDR (x : Fin n → ℝ) : ℝ :=
  if 0 < c.beta x then 1 - c.phiDR κ x / c.beta x else 1

variable {κ}

theorem cota_kappa {w} (hw : w ∈ dens (cubo (n + 1)) κ) (x : Fin n → ℝ) :
    ∫ u, w u * max (c.Z x u) 0 ∂cubo (n + 1) ≤ κ * c.EZpos x := by
  rw [EZpos, ← integral_const_mul]
  exact integral_mono (integravel_mul hw (c.integravel_Zpos x)) ((c.integravel_Zpos x).const_mul κ)
    fun u => mul_le_mul_of_nonneg_right (hw.2.1 u).2 (le_max_right _ _)

theorem le_phiDR {w} (hw : w ∈ dens (cubo (n + 1)) κ) (x : Fin n → ℝ) :
    ∫ u, w u * max (c.Z x u) 0 ∂cubo (n + 1) ≤ c.phiDR κ x :=
  le_csSup ⟨κ * c.EZpos x, by rintro _ ⟨w, hw, rfl⟩; exact c.cota_kappa hw x⟩ ⟨w, hw, rfl⟩

theorem phiDR_le (hκ : 1 ≤ κ) (x : Fin n → ℝ) {M : ℝ}
    (h : ∀ w ∈ dens (cubo (n + 1)) κ, ∫ u, w u * max (c.Z x u) 0 ∂cubo (n + 1) ≤ M) :
    c.phiDR κ x ≤ M :=
  csSup_le ⟨_, _, um_mem_dens hκ, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

/-- `φ^κ` pela definição do artigo ao pé da letra, com medidas `Q` no lugar das densidades. -/
theorem phiDR_eq_medidas (hκ : 1 ≤ κ) (x : Fin n → ℝ) :
    c.phiDR κ x = sSup {r | ∃ Q : Measure (Fin (n + 1) → ℝ), IsProbabilityMeasure Q ∧
      Q ≤ ENNReal.ofReal κ • cubo (n + 1) ∧ r = ∫ u, max (c.Z x u) 0 ∂Q} := by
  rw [medidas_eq (by linarith), phiDR]

/-! ## Cotas: parte (iii) do teorema -/

/-- `φ ≤ φ^κ`. -/
theorem EZpos_le_phiDR (hκ : 1 ≤ κ) (x : Fin n → ℝ) : c.EZpos x ≤ c.phiDR κ x := by
  simpa [EZpos] using c.le_phiDR (um_mem_dens hκ) x

/-- `φ^κ ≤ κ φ`. -/
theorem phiDR_le_kappa (hκ : 1 ≤ κ) (x : Fin n → ℝ) : c.phiDR κ x ≤ κ * c.EZpos x :=
  c.phiDR_le hκ x fun _ hw => c.cota_kappa hw x

/-- `φ^κ ≤ β` no ortante. -/
theorem phiDR_le_beta (hκ : 1 ≤ κ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    c.phiDR κ x ≤ c.beta x := by
  refine c.phiDR_le hκ x fun w hw => ?_
  have h := integral_mono_ae (integravel_mul hw (c.integravel_Zpos x))
    ((integravel_dens hw).mul_const (c.beta x)) ((c.ae_Z_le_beta hx).mono fun u hu =>
      mul_le_mul_of_nonneg_left (max_le hu (c.beta_nonneg x)) (hw.2.1 u).1)
  rwa [integral_mul_const, hw.2.2, one_mul] at h

/-- `φ^κ` cresce com `κ`. -/
theorem phiDR_mono {κ' : ℝ} (hκ : 1 ≤ κ) (h : κ ≤ κ') (x : Fin n → ℝ) :
    c.phiDR κ x ≤ c.phiDR κ' x :=
  c.phiDR_le hκ x fun _ hw =>
    c.le_phiDR ⟨hw.1, fun u => ⟨(hw.2.1 u).1, (hw.2.1 u).2.trans h⟩, hw.2.2⟩ x

/-- **Sanduíche da nota DR**: `1 - κ(1-η) ≤ η_DR ≤ η` e `0 ≤ η_DR ≤ 1`, para `x ≥ 0`.
Daí `η_DR → η` quando `κ → 1`. -/
theorem etaDR_sanduiche (hκ : 1 ≤ κ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    1 - κ * (1 - c.eta x) ≤ c.etaDR κ x ∧ c.etaDR κ x ≤ c.eta x ∧ c.etaDR κ x ∈ Icc (0 : ℝ) 1 := by
  unfold etaDR eta
  split_ifs with hb
  · have h1 := div_le_div_of_nonneg_right (c.EZpos_le_phiDR hκ x) hb.le
    have h2 := div_le_div_of_nonneg_right (c.phiDR_le_kappa hκ x) hb.le
    have h3 := (div_le_one hb).2 (c.phiDR_le_beta hκ hx)
    have h4 := div_nonneg (c.EZpos_nonneg x) hb.le
    rw [mul_div_assoc] at h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · simp

/-- `η_DR → η` quando `κ ↓ 1`. -/
theorem etaDR_tendsto {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Tendsto (fun κ => c.etaDR κ x) (𝓝[≥] 1) (𝓝 (c.eta x)) := by
  have h : Tendsto (fun κ : ℝ => 1 - κ * (1 - c.eta x)) (𝓝[≥] 1) (𝓝 (c.eta x)) := by
    have : Continuous fun κ : ℝ => 1 - κ * (1 - c.eta x) := by fun_prop
    have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ici 1))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with κ hκ
  exacts [(c.etaDR_sanduiche hκ hx).1, (c.etaDR_sanduiche hκ hx).2.1]

/-! ## Forma fechada: parte (ii) do teorema -/

/-- `E[(Z-q)⁺] = ∫_q^β P(Z > t) dt`, para `0 ≤ q ≤ β` e `x ≥ 0`. -/
theorem excesso_eq {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ c.beta x) :
    ∫ u, max (max (c.Z x u) 0 - q) 0 ∂cubo (n + 1)
      = ∫ t in q..c.beta x, (cubo (n + 1)).real {u | t < c.Z x u} := by
  have hint : Integrable (fun u => max (max (c.Z x u) 0 - q) 0) (cubo (n + 1)) :=
    ((c.integravel_Zpos x).sub (integrable_const q)).pos_part
  have e : ∀ t, 0 ≤ t → {u | t < max (max (c.Z x u) 0 - q) 0} = {u | t + q < c.Z x u} := by
    intro t ht
    ext u
    simp only [mem_ofPred_eq, lt_max_iff, lt_sub_iff_add_lt]
    constructor
    · rintro ((h | h) | h)
      · exact h
      · linarith
      · linarith
    · exact fun h => Or.inl (Or.inl h)
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := Ioc 0 (c.beta x - q)) Ioc_subset_Ioi_self]
  · rw [← intervalIntegral.integral_of_le (by linarith)]
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := c.beta x - q)
      (fun t => (cubo (n + 1)).real {u | t < c.Z x u}) q
    rw [zero_add, sub_add_cancel] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [e t ht.1]
  · rintro t ⟨ht0, ht⟩
    have ht0' : 0 < t := ht0
    have htb : c.beta x < t + q := by
      by_contra h
      exact ht ⟨ht0, by linarith⟩
    rw [e t ht0'.le, measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    have := c.ae_Z_le_beta hx
    rw [ae_iff] at this
    exact measure_mono_null (fun u (hu : t + q < _) => not_le.2 (htb.trans hu)) this

/-- **Forma fechada: `φ^κ` é o CVaR de nível `1 - 1/κ` de `Z⁺`** (parte (ii)). Para `x ≥ 0`
e `κ ≥ 1` existe `q ∈ [0, β]`, quantil de ordem `1 - 1/κ` de `Z⁺`, com
`φ^κ = q + κ ∫_q^β P(Z > t) dt = q + κ E[(Z⁺ - q)⁺]`; esse valor é o mínimo de `s + κ E[(Z⁺ - s)⁺]`
sobre `s` real (Rockafellar-Uryasev), e o supremo que define `φ^κ` é atingido. Não supõe incerteza
de verdade: o átomo em `q` é tratado. -/
theorem phiDR_fechada (hκ : 1 ≤ κ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ q ∈ Icc 0 (c.beta x),
      (cubo (n + 1)).real {u | q < max (c.Z x u) 0} ≤ 1 / κ ∧
      1 / κ ≤ (cubo (n + 1)).real {u | q ≤ max (c.Z x u) 0} ∧
      c.phiDR κ x = q + κ * ∫ t in q..c.beta x, (cubo (n + 1)).real {u | t < c.Z x u} ∧
      (∀ s, c.phiDR κ x ≤ s + κ * ∫ u, max (max (c.Z x u) 0 - s) 0 ∂cubo (n + 1)) ∧
      ∃ w ∈ dens (cubo (n + 1)) κ,
        ∫ u, w u * max (c.Z x u) 0 ∂cubo (n + 1) = c.phiDR κ x := by
  have hm : Measurable fun u => max (c.Z x u) 0 := ((c.continuous_Z x).max continuous_const).measurable
  obtain ⟨q, hq, h1, h2⟩ := existe_quantil (μ := cubo (n + 1)) hκ hm (fun _ => le_max_right _ _)
    (c.beta_nonneg x) ((c.ae_Z_le_beta hx).mono fun u hu => max_le hu (c.beta_nonneg x))
  obtain ⟨w, hw, hwe⟩ := atinge_dual hκ hm (c.integravel_Zpos x) h1 h2
  have hle : ∀ s, c.phiDR κ x ≤ s + κ * ∫ u, max (max (c.Z x u) 0 - s) 0 ∂cubo (n + 1) :=
    fun s => c.phiDR_le hκ x fun w hw => cota_dual hw (c.integravel_Zpos x) s
  have heq : c.phiDR κ x = q + κ * ∫ u, max (max (c.Z x u) 0 - q) 0 ∂cubo (n + 1) :=
    le_antisymm (hle q) (hwe ▸ c.le_phiDR hw x)
  exact ⟨q, hq, h1, h2, by rw [heq, c.excesso_eq hx hq.1 hq.2], hle, w, hw, by rw [hwe, heq]⟩

/-! ## Convexidade -/

/-- **`φ^κ` é convexa em todo o `ℝⁿ`** (parte (i)). -/
theorem convexOn_phiDR (hκ : 1 ≤ κ) : ConvexOn ℝ univ (c.phiDR κ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => c.phiDR_le hκ _ fun w hw => ?_⟩
  simp only [smul_eq_mul]
  have hX := integravel_mul hw (c.integravel_Zpos x)
  have hY := integravel_mul hw (c.integravel_Zpos y)
  have h1 : ∫ u, w u * max (c.Z (a • x + b • y) u) 0 ∂cubo (n + 1)
      ≤ ∫ u, (a * (w u * max (c.Z x u) 0) + b * (w u * max (c.Z y u) 0)) ∂cubo (n + 1) := by
    refine integral_mono (integravel_mul hw (c.integravel_Zpos _))
      ((hX.const_mul a).add (hY.const_mul b)) fun u => ?_
    have h2 : max (c.Z (a • x + b • y) u) 0 ≤ a * max (c.Z x u) 0 + b * max (c.Z y u) 0 := by
      rw [Z_comb c x y hab]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    refine (mul_le_mul_of_nonneg_left h2 (hw.2.1 u).1).trans_eq ?_
    ring
  rw [integral_add (hX.const_mul a) (hY.const_mul b), integral_const_mul, integral_const_mul] at h1
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (c.le_phiDR hw x) ha)
    (mul_le_mul_of_nonneg_left (c.le_phiDR hw y) hb))

theorem continuous_phiDR (hκ : 1 ≤ κ) : Continuous (c.phiDR κ) :=
  continuousOn_univ.1 ((c.convexOn_phiDR hκ).continuousOn isOpen_univ)

/-- `φ^κ = 0` se e só se `sup Z ≤ 0`, no ortante. -/
theorem phiDR_eq_zero_iff (hκ : 1 ≤ κ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    c.phiDR κ x = 0 ↔ c.supZ x ≤ 0 := by
  rw [← c.EZpos_eq_zero_iff hx]
  constructor
  · intro h
    exact le_antisymm (h ▸ c.EZpos_le_phiDR hκ x) (c.EZpos_nonneg x)
  · intro h
    refine le_antisymm ?_ ((c.EZpos_nonneg x).trans (c.EZpos_le_phiDR hκ x))
    simpa [h] using c.phiDR_le_kappa hκ x

/-- **Nota DR 1 se e só se `β = 0`** (uma restrição). -/
theorem etaDR_eq_one_iff (hκ : 1 ≤ κ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    c.etaDR κ x = 1 ↔ c.beta x = 0 := by
  constructor
  · intro h
    refine (c.eta_eq_one_iff hx).1 (le_antisymm (c.eta_mem_Icc hx).2 ?_)
    rw [← h]; exact (c.etaDR_sanduiche hκ hx).2.1
  · intro h; simp [etaDR, h]

theorem le_etaDR_iff (hκ : 1 ≤ κ) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : τ ≤ 1) :
    τ ≤ c.etaDR κ x ↔ c.phiDR κ x ≤ (1 - τ) * c.beta x := by
  unfold etaDR
  split_ifs with hb
  · rw [le_sub_comm, div_le_iff₀ hb]
  · have h0 : c.beta x = 0 := le_antisymm (not_lt.1 hb) (c.beta_nonneg x)
    have := c.phiDR_le_beta hκ hx
    simp only [h0, mul_zero] at *
    exact ⟨fun _ => this, fun _ => hτ⟩

/-- **O conjunto de planos com nota DR mínima é convexo e fechado** (parte (iv)), para todo
`τ` real, com a mesma colagem da nota comum e com `β = 0` incluído. -/
theorem superNivelDR (hκ : 1 ≤ κ) (τ : ℝ) :
    Convex ℝ {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaDR κ x} ∧
      IsClosed {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaDR κ x} := by
  rcases lt_or_ge 1 τ with hτ | hτ
  · have : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaDR κ x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hx => (c.etaDR_sanduiche hκ hx).2.2.2.trans_lt hτ
    rw [this]; exact ⟨convex_empty, isClosed_empty⟩
  constructor
  · have hu : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaDR κ x}
        = {x ∈ {x | ∀ i, 0 ≤ x i} | c.supZ x ≤ 0} ∪
          {x ∈ {x | ∀ i, 0 ≤ x i} | c.phiDR κ x - (1 - τ) * c.supZ x ≤ 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, ← and_or_left]
      refine and_congr_right fun hx => ?_
      rw [c.le_etaDR_iff hκ hx hτ]
      rcases le_total (c.supZ x) 0 with h | h
      · have hE := (c.phiDR_eq_zero_iff hκ hx).2 h
        simp [beta, h, hE]
      · rw [beta, max_eq_left h, sub_nonpos]
        refine ⟨Or.inr, fun k => k.elim (fun k => ?_) id⟩
        have h0 := le_antisymm k h
        rw [(c.phiDR_eq_zero_iff hκ hx).2 k, h0, mul_zero]
    have hD := convex_ortante n
    rw [hu]
    refine convex_colagem ⟨hD, fun x _ y _ a b _ _ hab => (c.supZ_comb x y hab).le⟩
      ⟨hD, fun x _ y _ a b _ _ hab => (c.supZ_comb x y hab).ge⟩
      ⟨hD, fun x _ y _ a b ha hb hab => ?_⟩ fun x hx h0 => ?_
    · have h1 := (c.convexOn_phiDR hκ).2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at h1 ⊢
      rw [c.supZ_comb x y hab]
      linarith
    · simp [h0, (c.phiDR_eq_zero_iff hκ hx).2 h0.le]
  · have hu : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaDR κ x}
        = {x | (∀ i, 0 ≤ x i) ∧ c.phiDR κ x ≤ (1 - τ) * c.beta x} :=
      Set.ext fun x => and_congr_right fun hx => c.le_etaDR_iff hκ hx hτ
    rw [hu]
    exact (isClosed_ortante n).inter
      (isClosed_le (c.continuous_phiDR hκ) (continuous_const.mul c.continuous_beta))

end Restricao

namespace ExemploDR

open DR ContraRC ExemploMedia

/-- **Exemplo**: `Z = x - U`, `U` uniforme em `[0,2]`, `x = 1`, `κ = 2`. A nota comum é `3/4` e a
nota DR é `1/2`. Aqui `P(Z > 0) = 1/2 = 1/κ`: toda a massa extra vai para a violação e a cota
`φ^κ ≤ κφ` é atingida. -/
theorem etaDR_exemplo : incerta.eta ![1] = 3 / 4 ∧ incerta.etaDR 2 ![1] = 1 / 2 := by
  have hφ : incerta.EZpos ![1] = 1 / 4 := by
    rw [EZpos_incerta (by norm_num) (by norm_num)]; norm_num
  have hb : incerta.beta ![1] = 1 := by rw [Restricao.beta, supZ_incerta]; norm_num
  have hp : (cubo 2).real {u | 0 < incerta.Z ![1] u} = 1 / 2 := by
    have h := exposicao_incerta
    have hc : ∀ u, incerta.coef u 0 = 1 := fun u => by simp [incerta, linha, Restricao.coef]
    simp only [Restricao.exposicao, hc] at h
    simpa using h
  have hs : {u : Fin 2 → ℝ | 0 < max (incerta.Z ![1] u) 0} = {u | 0 < incerta.Z ![1] u} := by
    ext u; simp
  have hm : Measurable fun u => max (incerta.Z ![1] u) 0 :=
    ((incerta.continuous_Z _).max continuous_const).measurable
  obtain ⟨w, hw, hwe⟩ := atinge_dual (μ := cubo 2) (κ := 2) (q := 0) (by norm_num) hm
    (incerta.integravel_Zpos ![1]) (by rw [hs, hp]) (by
      have : {u : Fin 2 → ℝ | 0 ≤ max (incerta.Z ![1] u) 0} = univ :=
        by ext u; simp
      rw [this, probReal_univ]; norm_num)
  have h1 := incerta.le_phiDR hw ![1]
  have h2 := incerta.phiDR_le_kappa (κ := 2) (by norm_num) ![1]
  have h3 : ∫ u, max (max (incerta.Z ![1] u) 0 - 0) 0 ∂cubo 2 = 1 / 4 := by
    rw [← hφ, Restricao.EZpos]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp
  rw [hwe, h3] at h1
  rw [hφ] at h2
  constructor
  · rw [eta_incerta (by norm_num) (by norm_num)]; norm_num
  · rw [Restricao.etaDR, hb, ite_eq_left one_pos, le_antisymm h2 (by linarith)]
    norm_num

end ExemploDR

end Hardness
