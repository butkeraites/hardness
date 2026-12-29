/-
# Cortes globais e nota mínima máxima

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`: Teorema
`thm:opt-rc`, parte (iii), e Teorema `thm:opt-maximin`, partes (i) e (ii). A bisseção, parte (iii),
está em `ConvexBissecao.lean`.
-/
import Hardness.ConvexGrad

open MeasureTheory Set Filter Topology

namespace Hardness

namespace Restricao

variable {n : ℕ} (c : Restricao n)

theorem integravel_Z (x : Fin n → ℝ) : Integrable (c.Z x) (cubo (n + 1)) :=
  integravel_cubo (c.continuous_Z x)

/-- **`E[Z⁺]` é o maior valor de `E[w Z]`** entre os pesos mensuráveis `w` com valores em `[0,1]`,
atingido em `w = 1{Z > 0}` (`thm:opt-rc`, parte (iii)). -/
theorem isGreatest_pesos (x : Fin n → ℝ) :
    IsGreatest ((fun w : (Fin (n + 1) → ℝ) → ℝ => ∫ u, w u * c.Z x u ∂cubo (n + 1)) ''
      {w | Measurable w ∧ ∀ u, w u ∈ Icc (0 : ℝ) 1}) (c.EZpos x) := by
  constructor
  · refine ⟨{u | 0 < c.Z x u}.indicator fun _ => 1,
      ⟨measurable_const.indicator (c.medivel_falha x), fun u => ?_⟩, ?_⟩
    · by_cases h : u ∈ {u | 0 < c.Z x u} <;> simp [h]
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases h : 0 < c.Z x u
      · simp [h, h.le]
      · simp [h, not_lt.1 h]
  · rintro _ ⟨w, ⟨hw, hw1⟩, rfl⟩
    refine integral_mono ((c.integravel_Z x).bdd_mul (c := 1) hw.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)) (c.integravel_Zpos x) fun u => ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hw1 u).1]; exact (hw1 u).2
    · exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hw1 u).1).trans
        (mul_le_of_le_one_left (le_max_right _ _) (hw1 u).2)

/-- `E[b 1{Z(x) > 0}]`, o lado direito do corte. -/
noncomputable def rhsExposto (x : Fin n → ℝ) : ℝ := ∫ u in {u | 0 < c.Z x u}, c.rhs u ∂cubo (n + 1)

/-- `∫_{Z(x) > 0} Z(y)` em termos dos coeficientes do corte. -/
theorem integral_corte (x y : Fin n → ℝ) :
    ∫ u in {u | 0 < c.Z x u}, c.Z y u ∂cubo (n + 1)
      = ∑ i, c.exposicao x i * y i - c.rhsExposto x := by
  have hi : ∀ i, Integrable (fun u => c.coef u i * y i) (cubo (n + 1)) :=
    fun i => integravel_cubo (by unfold coef; fun_prop)
  have hb : Integrable c.rhs (cubo (n + 1)) := integravel_cubo (by unfold rhs; fun_prop)
  simp only [Z]
  rw [integral_sub (integrable_finsetSum _ fun i _ => (hi i).integrableOn) hb.integrableOn,
    integral_finsetSum _ fun i _ => (hi i).integrableOn]
  simp only [integral_mul_const]
  rfl

theorem integral_exposta (x : Fin n → ℝ) :
    ∫ u in {u | 0 < c.Z x u}, c.Z x u ∂cubo (n + 1) = c.EZpos x := by
  rw [← integral_indicator (c.medivel_falha x), EZpos]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases h : 0 < c.Z x u
  · simp [h, h.le]
  · simp [h, not_lt.1 h]

/-- `E[Z⁺] ≤ sup Z · P(Z > 0)` para `x ≥ 0`. -/
theorem EZpos_le_supZ_mul_p {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : c.EZpos x ≤ c.supZ x * c.p x := by
  rw [← integral_exposta, mul_comm]
  have h := setIntegral_mono_ae (c.integravel_Z x).integrableOn
    (integrable_const (c.supZ x)).integrableOn (s := {u | 0 < c.Z x u})
    (ae_mem_cubo.mono fun u hu => c.Z_le_supZ hx hu)
  simpa [p] using h

/-- **O corte vale em todo o supernível** (eq. `eq:opt-cut`). Se
`x ≥ 0` não cumpre a meta, `η(x) < τ ≤ 1`, então o corte linear
`Σ (E[a_i 1{Z(x)>0}] - (1-τ) hi_i) y_i ≤ E[b 1{Z(x)>0}] - (1-τ) bLo`
vale para todo `y` com `y ≥ 0` e `η(y) ≥ τ`, nos dois ramos, e é violado estritamente em `x`.
Sem hipótese de incerteza de verdade. -/
theorem corte_global {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : τ ≤ 1) (hv : c.eta x < τ) :
    (∀ y ∈ c.superNivel τ, ∑ i, (c.exposicao x i - (1 - τ) * c.hi i) * y i
        ≤ c.rhsExposto x - (1 - τ) * c.bLo) ∧
      c.rhsExposto x - (1 - τ) * c.bLo < ∑ i, (c.exposicao x i - (1 - τ) * c.hi i) * x i := by
  have conta : ∀ y : Fin n → ℝ, ∑ i, (c.exposicao x i - (1 - τ) * c.hi i) * y i
      - (c.rhsExposto x - (1 - τ) * c.bLo)
      = ∫ u in {u | 0 < c.Z x u}, c.Z y u ∂cubo (n + 1) - (1 - τ) * c.supZ y := by
    intro y
    have : ∑ i, (c.exposicao x i - (1 - τ) * c.hi i) * y i
        = ∑ i, c.exposicao x i * y i - (1 - τ) * ∑ i, c.hi i * y i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, integral_corte, supZ]; ring
  have hs : 0 < c.supZ x := by
    by_contra hc
    exact absurd (c.le_eta_iff hx hτ |>.2 (by
      rw [(c.EZpos_eq_zero_iff hx).2 (not_lt.1 hc)]
      exact mul_nonneg (by linarith) (c.beta_nonneg x))) (not_le.2 hv)
  have hφ : (1 - τ) * c.supZ x < c.EZpos x := by
    have h := mt (c.le_eta_iff hx hτ).2 (not_le.2 hv)
    rwa [beta, max_eq_left hs.le, not_le] at h
  have hp : 1 - τ < c.p x := by
    have h := hφ.trans_le (c.EZpos_le_supZ_mul_p hx)
    rw [mul_comm (c.supZ x)] at h
    exact lt_of_mul_lt_mul_right h hs.le
  constructor
  · intro y hy
    rw [← sub_nonpos, conta, sub_nonpos]
    rcases le_total (c.supZ y) 0 with h | h
    · have h1 := setIntegral_mono_ae (c.integravel_Z y).integrableOn
        (integrable_const (c.supZ y)).integrableOn (s := {u | 0 < c.Z x u})
        (ae_mem_cubo.mono fun u hu => c.Z_le_supZ hy.1 hu)
      have h2 : ∫ _ in {u | 0 < c.Z x u}, c.supZ y ∂cubo (n + 1) = c.p x * c.supZ y := by
        simp [p]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonpos_right hp.le h)
    · have h1 : ∫ u in {u | 0 < c.Z x u}, c.Z y u ∂cubo (n + 1) ≤ c.EZpos y := by
        refine (setIntegral_mono (c.integravel_Z y).integrableOn (c.integravel_Zpos y).integrableOn
          fun u => le_max_left _ _).trans ?_
        exact setIntegral_le_integral (c.integravel_Zpos y)
          (Eventually.of_forall fun u => le_max_right _ _)
      have h2 := (c.le_eta_iff hy.1 hτ).1 hy.2
      rw [beta, max_eq_left h] at h2
      exact h1.trans h2
  · rw [← sub_pos, conta, integral_exposta]
    linarith

end Restricao

/-! ## Nota mínima máxima -/

section Maximin

variable {m n : ℕ} [Nonempty (Fin m)] (cs : Fin m → Restricao n) {X : Set (Fin n → ℝ)}

/-- **O máximo da nota mínima é atingido**, para `X` compacto e não vazio no ortante. A
nota pode não ser contínua; basta que os superníveis sejam fechados. -/
theorem maximin_atingido (hX : IsCompact X) (hne : X.Nonempty) (h0 : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    ∃ x ∈ X, ∀ y ∈ X, ⨅ j, (cs j).eta y ≤ ⨅ j, (cs j).eta x := by
  let f : (Fin n → ℝ) → ℝ := fun x => ⨅ j, (cs j).eta x
  have hK : ∀ y : X, IsClosed (superNivelTodas cs fun _ => f y) :=
    fun y => isClosed_superNivelTodas cs _
  have hmem : ∀ (t : ℝ) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → t ≤ f x →
      x ∈ superNivelTodas cs fun _ => t :=
    fun t x hx ht => ⟨hx, (le_ciInf_iff (finite_range _).bddBelow).1 ht⟩
  have : Nonempty X := hne.to_subtype
  by_contra hc
  push Not at hc
  have hdis : Disjoint X (⋂ y : X, superNivelTodas cs fun _ => f y) := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨hxX, hx⟩
    obtain ⟨y, hyX, hy⟩ := hc x hxX
    exact absurd (le_ciInf ((mem_iInter.1 hx ⟨y, hyX⟩).2)) (not_le.2 hy)
  obtain ⟨y, hy⟩ := hX.elim_directed_family_closed _ hK hdis fun a b => by
    rcases le_total (f a) (f b) with h | h
    · exact ⟨b, fun x hx => ⟨hx.1, fun j => h.trans (hx.2 j)⟩, subset_rfl⟩
    · exact ⟨a, subset_rfl, fun x hx => ⟨hx.1, fun j => h.trans (hx.2 j)⟩⟩
  exact hy.notMem_of_mem_left y.2 (hmem _ _ (h0 _ y.2) le_rfl)

/-- **O máximo vale 1 se e só se `X` tem um plano fortemente viável**: um `x ∈ X` que
cumpre toda restrição para todos os dados das caixas. -/
theorem maximin_um_iff (hX : IsCompact X) (hne : X.Nonempty) (h0 : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    (⨆ x : X, ⨅ j, (cs j).eta x) = 1 ↔
      ∃ x ∈ X, ∀ j, ∀ d ∈ (cs j).caixa, ∑ i, d.1 i * x i - d.2 ≤ 0 := by
  have hle : ∀ x ∈ X, ⨅ j, (cs j).eta x ≤ 1 := fun x hx =>
    (ciInf_le (finite_range _).bddBelow (Classical.arbitrary _)).trans
      ((cs _).eta_mem_Icc (h0 x hx)).2
  have : Nonempty X := hne.to_subtype
  have hbd : BddAbove (range fun x : X => ⨅ j, (cs j).eta x) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact hle x x.2⟩
  constructor
  · intro h
    obtain ⟨x, hx, hmax⟩ := maximin_atingido cs hX hne h0
    refine ⟨x, hx, fun j => ?_⟩
    rw [← (cs j).beta_eq_zero_iff_forall (h0 x hx), ← (cs j).eta_eq_one_iff (h0 x hx)]
    refine le_antisymm ((cs j).eta_mem_Icc (h0 x hx)).2 ?_
    rw [← h]
    exact (ciSup_le fun y : X => hmax y y.2).trans (ciInf_le (finite_range _).bddBelow j)
  · rintro ⟨x, hx, h⟩
    refine le_antisymm (ciSup_le fun y => hle y y.2) ?_
    refine le_trans (le_ciInf fun j => ?_) (le_ciSup hbd ⟨x, hx⟩)
    exact (((cs j).eta_eq_one_iff (h0 x hx)).2
      (((cs j).beta_eq_zero_iff_forall (h0 x hx)).2 (h j))).ge

end Maximin

end Hardness
