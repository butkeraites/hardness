/-
# Lema de Farkas para um número finito de desigualdades

A mathlib v4.37.1 tem a versão topológica (cone fechado), não esta. A prova é a indução algébrica de
D. Bartl, refeita aqui; não usa topologia.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

namespace Hardness

/-- **Farkas, caso finito**: se toda direção com `a_l x ≤ 0` para `l ∈ s` tem `b x ≤ 0`, então `b` é
combinação dos `a_l` com coeficientes não negativos. -/
theorem farkas {ι E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι) (a : ι → E →ₗ[ℝ] ℝ)
    (b : E →ₗ[ℝ] ℝ) (h : ∀ x, (∀ l ∈ s, a l x ≤ 0) → b x ≤ 0) :
    ∃ r : ι → ℝ, (∀ l, 0 ≤ r l) ∧ ∀ x, b x = ∑ l ∈ s, r l * a l x := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
    have h1 := h x (by simp)
    have h2 := h (-x) (by simp)
    rw [map_neg] at h2
    simp only [Finset.sum_empty]
    linarith
  | insert k s hk ih =>
    by_cases hs : ∀ x, (∀ l ∈ s, a l x ≤ 0) → b x ≤ 0
    · obtain ⟨r, hr, hb⟩ := ih a b hs
      refine ⟨fun l => if l = k then 0 else r l, fun l => ?_, fun x => ?_⟩
      · dsimp only; split_ifs; exacts [le_rfl, hr l]
      · rw [Finset.sum_insert hk, hb]
        simp only [ite_true, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun l hl => by rw [ite_eq_right (ne_of_mem_of_not_mem hl hk)]
    · push Not at hs
      obtain ⟨z, hz, hbz⟩ := hs
      have hkz : 0 < a k z := by
        by_contra hc
        refine absurd (h z fun l hl => ?_) (not_le.2 hbz)
        rcases Finset.mem_insert.1 hl with rfl | hl
        exacts [not_lt.1 hc, hz l hl]
      -- projeta ao longo de `z` no núcleo de `a k`
      obtain ⟨r, hr, hb⟩ := ih (fun l => a l - (a l z / a k z) • a k)
        (b - (b z / a k z) • a k) fun x hx => by
          have h1 := h (x - (a k x / a k z) • z) fun l hl => ?_
          · simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply,
              LinearMap.smul_apply] at h1 ⊢
            have e : b z / a k z * a k x = a k x / a k z * b z := by ring
            linarith
          · rcases Finset.mem_insert.1 hl with rfl | hl
            · simp only [map_sub, map_smul, smul_eq_mul]
              rw [div_mul_cancel₀ _ hkz.ne', sub_self]
            · have := hx l hl
              simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply,
                LinearMap.smul_apply] at this ⊢
              have e : a l z / a k z * a k x = a k x / a k z * a l z := by ring
              linarith
      have hneg : ∑ l ∈ s, r l * a l z ≤ 0 :=
        Finset.sum_nonpos fun l hl => mul_nonpos_of_nonneg_of_nonpos (hr l) (hz l hl)
      refine ⟨fun l => if l = k then (b z - ∑ l ∈ s, r l * a l z) / a k z else r l, fun l => ?_,
        fun x => ?_⟩
      · dsimp only
        split_ifs
        exacts [div_nonneg (by linarith) hkz.le, hr l]
      · have h1 := hb x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib] at h1
        have h2 : ∑ l ∈ s, r l * (a l z / a k z * a k x)
            = (∑ l ∈ s, r l * a l z) / a k z * a k x := by
          rw [Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h2] at h1
        rw [Finset.sum_insert hk]
        have h3 : ∑ l ∈ s, (if l = k then (b z - ∑ l ∈ s, r l * a l z) / a k z else r l) * a l x
            = ∑ l ∈ s, r l * a l x :=
          Finset.sum_congr rfl fun l hl => by rw [ite_eq_right (ne_of_mem_of_not_mem hl hk)]
        simp only [ite_true]
        rw [h3, sub_div, sub_mul]
        linarith

end Hardness
