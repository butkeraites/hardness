/-
# O gradiente da violação média

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Lema
`lem:opt-cvx`, parte (ii).
-/
import Hardness.ConvexKKTDefs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Filter Topology

namespace Hardness

/-- Um hiperplano tem medida zero no cubo. -/
theorem cubo_hiperplano {k : ℕ} (a : Fin k → ℝ) {i : Fin k} (hi : a i ≠ 0) (t : ℝ) :
    cubo k {u | ∑ j, a j * u j = t} = 0 := by
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ := ∑ j, a j • LinearMap.proj j
  have hf : ∀ u : Fin k → ℝ, f u = ∑ j, a j * u j := fun u => by simp [f]
  let s : AffineSubspace ℝ (Fin k → ℝ) := (AffineSubspace.mk' t ⊥).comap f.toAffineMap
  have hs : (s : Set (Fin k → ℝ)) = {u | ∑ j, a j * u j = t} := by
    ext u
    simp [s, hf, sub_eq_zero]
  have hne : s ≠ ⊤ := by
    intro h
    have h1 : ∀ u : Fin k → ℝ, ∑ j, a j * u j = t := fun u => by
      have : u ∈ (s : Set (Fin k → ℝ)) := by rw [h]; trivial
      rwa [hs] at this
    have h2 := h1 0
    have h3 := h1 (Pi.single i 1)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h2
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h3
    exact hi (h3.trans h2.symm)
  rw [cubo_eq_restrict, ← hs]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    (Measure.addHaar_affineSubspace _ s hne)

namespace Restricao

variable {n : ℕ} (c : Restricao n)

/-- **Com incerteza de verdade, `P(Z = 0) = 0`**. -/
theorem Z_ne_zero_ae {x : Fin n → ℝ} (hg : c.Genuina x) : ∀ᵐ u ∂cubo (n + 1), c.Z x u ≠ 0 := by
  let A : Fin (n + 1) → ℝ := Fin.cons (-(c.bHi - c.bLo)) fun i => (c.hi i - c.lo i) * x i
  have hA : ∀ u, c.Z x u = (∑ i, c.lo i * x i - c.bLo) + ∑ k, A k * u k := by
    intro u
    have : ∑ i, c.coef u i * x i
        = ∑ i, c.lo i * x i + ∑ i : Fin n, (c.hi i - c.lo i) * x i * u i.succ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold coef; ring
    rw [Fin.sum_univ_succ, Z, this, rhs]
    simp only [A, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨k, hk⟩ : ∃ k, A k ≠ 0 := by
    rcases hg with ⟨i, hi⟩ | h
    · exact ⟨i.succ, by simpa [A] using hi.ne'⟩
    · exact ⟨0, by simp only [A, Fin.cons_zero]; linarith⟩
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_)
    (cubo_hiperplano A hk (-(∑ i, c.lo i * x i - c.bLo)))
  have : c.Z x u = 0 := not_not.1 hu
  rw [hA] at this
  simp only [mem_ofPred_eq]
  linarith

/-- A linha sorteada, `y ↦ Σ a_i y_i`, como funcional linear contínuo. -/
noncomputable def linhaL (u : Fin (n + 1) → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, c.coef u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

theorem linhaL_apply (u : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : c.linhaL u y = ∑ i, c.coef u i * y i := by
  simp [linhaL]

theorem continuous_linhaL : Continuous c.linhaL := by
  unfold linhaL coef; fun_prop

theorem Z_eq_linhaL (x : Fin n → ℝ) (u) : c.Z x u = c.linhaL u x - c.rhs u := by
  rw [linhaL_apply, Z]

/-- A linha de exposição como funcional linear contínuo. -/
noncomputable def exposicaoL (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, c.exposicao x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

theorem exposicaoL_apply (x y : Fin n → ℝ) : c.exposicaoL x y = ∑ i, c.exposicao x i * y i := by
  simp [exposicaoL]

theorem medivel_falha (x : Fin n → ℝ) : MeasurableSet {u | 0 < c.Z x u} :=
  measurableSet_lt measurable_const (c.continuous_Z x).measurable

/-- **O gradiente da violação média é a linha de exposição** (parte (ii)): se há incerteza
de verdade em `x`, então `φ(x) = E[Z(x)⁺]` é diferenciável em `x` e `∂φ/∂x_i = E[a_i 1{Z(x) > 0}]`.
Vale para todo `x`, sem pedir `x ≥ 0`; `Genuina` usa o sinal de `x_i` como no artigo. -/
theorem hasFDerivAt_EZpos {x : Fin n → ℝ} (hg : c.Genuina x) :
    HasFDerivAt c.EZpos (c.exposicaoL x) x := by
  have hint : Integrable c.linhaL (cubo (n + 1)) := by
    rw [cubo_eq_restrict]
    exact c.continuous_linhaL.continuousOn.integrableOn_compact isCompact_Icc
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := cubo (n + 1))
    (F := fun y u => max (c.Z y u) 0) (x₀ := x) (s := univ)
    (F' := {u | 0 < c.Z x u}.indicator c.linhaL) (bound := fun u => ‖c.linhaL u‖) univ_mem
    (Eventually.of_forall fun y => (c.integravel_Zpos y).aestronglyMeasurable)
    (c.integravel_Zpos x) (hint.indicator (c.medivel_falha x)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_) hint.norm ?_
  · have e : ∫ u, {u | 0 < c.Z x u}.indicator c.linhaL u ∂cubo (n + 1) = c.exposicaoL x := by
      rw [integral_indicator (c.medivel_falha x)]
      ext y
      rw [ContinuousLinearMap.integral_apply hint.integrableOn, exposicaoL_apply]
      simp only [linhaL_apply]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_mul_const, exposicao]
      · intro i _
        exact (integravel_cubo (by unfold coef; fun_prop)).integrableOn
    rw [← e]
    exact key.2
  · refine LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_
    have h1 : c.Z y u - c.Z z u = c.linhaL u (y - z) := by
      rw [Z_eq_linhaL, Z_eq_linhaL, map_sub]; ring
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [h1, ← Real.norm_eq_abs]
    simpa using (c.linhaL u).le_opNorm (y - z)
  · filter_upwards [c.Z_ne_zero_ae hg] with u hu
    have hZ : HasFDerivAt (fun y => c.Z y u) (c.linhaL u) x := by
      simp only [Z_eq_linhaL]
      exact (c.linhaL u).hasFDerivAt.sub_const _
    rcases lt_or_gt_of_ne hu with h | h
    · rw [indicator_of_notMem (by simpa using h.le)]
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hZ.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact max_eq_right hy.le
    · rw [indicator_of_mem (by simpa using h)]
      refine hZ.congr_of_eventuallyEq ?_
      filter_upwards [hZ.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact max_eq_left hy.le

/-- Onde o pior caso é `≤ 0`, a linha de exposição é zero. -/
theorem exposicao_eq_zero {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : c.supZ x ≤ 0) (i : Fin n) :
    c.exposicao x i = 0 := by
  refine setIntegral_measure_zero _ ?_
  have h := (c.beta_eq_zero_iff_ae hx).1 (max_eq_right hs)
  rw [ae_iff] at h
  simpa only [not_le] using h

/-! ## `ψ` numa reta -/

/-- Derivada de `ψ_τ` em `x` na direção `e`: `Σ (E[a_i 1{Z>0}] - (1-τ) hi_i) e_i`. -/
noncomputable def dpsi (x : Fin n → ℝ) (τ : ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, (c.exposicao x i - (1 - τ) * c.hi i) • LinearMap.proj i

theorem dpsi_apply (x : Fin n → ℝ) (τ : ℝ) (e : Fin n → ℝ) :
    c.dpsi x τ e = ∑ i, (c.exposicao x i - (1 - τ) * c.hi i) * e i := by simp [dpsi]

theorem supZ_reta (x e : Fin n → ℝ) (t : ℝ) :
    c.supZ (x + t • e) = c.supZ x + t * ∑ i, c.hi i * e i := by
  simp only [supZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have : ∑ i, c.hi i * (t * e i) = ∑ i, t * (c.hi i * e i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem hasDerivAt_psi {x : Fin n → ℝ} (hg : c.Genuina x) (τ : ℝ) (e : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => c.psi (x + t • e) τ) (c.dpsi x τ e) 0 := by
  have hr : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h1 : HasDerivAt (fun t : ℝ => c.EZpos (x + t • e)) (c.exposicaoL x e) 0 := by
    have h0 : HasFDerivAt c.EZpos (c.exposicaoL x) (x + (0 : ℝ) • e) := by
      simpa using c.hasFDerivAt_EZpos hg
    exact h0.comp_hasDerivAt (0 : ℝ) hr
  have h2 : HasDerivAt (fun t : ℝ => (1 - τ) * c.supZ (x + t • e))
      ((1 - τ) * ∑ i, c.hi i * e i) 0 := by
    simp only [supZ_reta]
    refine HasDerivAt.const_mul _ ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ i, c.hi i * e i)).const_add (c.supZ x)
  have h3 := h1.sub h2
  have e1 : c.dpsi x τ e = c.exposicaoL x e - (1 - τ) * ∑ i, c.hi i * e i := by
    rw [dpsi_apply, exposicaoL_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  exact h3

theorem convexOn_psi {τ : ℝ} : ConvexOn ℝ univ fun x => c.psi x τ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 := c.convexOn_EZpos.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul, psi] at h1 ⊢
  rw [c.supZ_comb x y hab]
  linarith

/-- Desigualdade do gradiente para `ψ`. -/
theorem dpsi_le {x : Fin n → ℝ} (hg : c.Genuina x) (τ : ℝ) (e : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    t * c.dpsi x τ e ≤ c.psi (x + t • e) τ - c.psi x τ := by
  have hc : ConvexOn ℝ univ fun t : ℝ => c.psi (x + t • e) τ := by
    refine ⟨convex_univ, fun s _ r _ a b ha hb hab => ?_⟩
    have h := (c.convexOn_psi (τ := τ)).2 (mem_univ (x + s • e)) (mem_univ (x + r • e)) ha hb hab
    have e1 : a • (x + s • e) + b • (x + r • e) = x + (a • s + b • r) • e := by
      have : b = 1 - a := by linarith
      subst this
      simp only [smul_eq_mul]
      module
    rwa [e1] at h
  have h := hc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ t) ht (c.hasDerivAt_psi hg τ e)
  rw [slope_def_field, le_div_iff₀ (by linarith)] at h
  simp only [zero_smul, add_zero, sub_zero] at h
  linarith

/-- Derivada negativa: `ψ` desce logo depois de `x` nessa direção. -/
theorem psi_desce {x : Fin n → ℝ} (hg : c.Genuina x) {τ : ℝ} {e : Fin n → ℝ}
    (h : c.dpsi x τ e < 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, c.psi (x + t • e) τ < c.psi x τ := by
  have h1 := (c.hasDerivAt_psi hg τ e).tendsto_slope_zero_right
  filter_upwards [h1.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with t ht ht0
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have ht0' : 0 < t := ht0
  have := (mul_neg_iff.1 ht).resolve_right fun k => absurd k.1 (not_lt.2 (inv_pos.2 ht0').le)
  linarith [this.2]

@[fun_prop]
theorem continuous_psi (τ : ℝ) : Continuous fun x => c.psi x τ := by unfold psi; fun_prop

end Restricao

end Hardness
