/-
# Exemplos concretos para gradiente, KKT, cortes e nota mínima máxima

Cada exemplo cumpre todas as hipóteses do teorema e dá números, para mostrar que os enunciados não
são vazios.
-/
import Hardness.ConvexContra
import Hardness.ConvexCorte
import Hardness.ConvexKKT

open MeasureTheory Set

namespace Hardness

namespace ExemploOtimo

open ExemploMedia ExemploRC ContraRC

theorem genuina_incerta (x : Fin 1 → ℝ) : incerta.Genuina x := Or.inr (by norm_num [incerta, linha])

/-- **Gradiente**: `Z = x - U`, `U` uniforme em `[0,2]`, `φ(x) = x²/4`. Em `x = 1` o teorema dá a
derivada `1/2`, igual à de `x²/4`. -/
theorem gradiente : HasFDerivAt incerta.EZpos (incerta.exposicaoL ![1]) ![1] ∧
    incerta.exposicaoL ![1] ![1] = 1 / 2 := by
  refine ⟨incerta.hasFDerivAt_EZpos (genuina_incerta _), ?_⟩
  rw [Restricao.exposicaoL_apply]
  simp [exposicao_incerta]

theorem mem_incerta (t : ℝ) :
    ![t] ∈ viavelRC (fun _ : Fin 1 => incerta) (poliedro A d) (fun _ => 3 / 4) ↔ 0 ≤ t ∧ t ≤ 1 := by
  rw [mem_viavel]
  constructor
  · rintro ⟨⟨h0, h2⟩, h⟩
    have := h 0
    rw [eta_incerta h0 h2] at this
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0, by linarith⟩, fun _ => ?_⟩
    rw [eta_incerta h0 (by linarith)]
    linarith

/-- **KKT, com a meta ativa**: maximizar `x` em `[0,2]` com `η ≥ 3/4`. O ótimo é `x = 1`,
as hipóteses de `kkt` valem e todo par de multiplicadores tem `λ = 4 ≠ 0`. -/
theorem kkt_exemplo : (∃ lam mu,
      Multiplicadores (fun _ : Fin 1 => incerta) A d ![-1] (fun _ => 3 / 4) ![1] lam mu) ∧
    ∀ lam mu, Multiplicadores (fun _ : Fin 1 => incerta) A d ![-1] (fun _ => 3 / 4) ![1] lam mu →
      lam 0 = 4 := by
  constructor
  · refine kkt _ _ _ _ _ _ (fun y hy i => ?_) (fun _ => by norm_num)
      ⟨(mem_incerta 1).2 (by norm_num), fun y hy => ?_⟩ ⟨![1 / 2], ?_, fun _ => Or.inr ?_⟩
      fun _ _ => genuina_incerta _
    · rw [Subsingleton.elim i 0]; exact ((mem_X y).1 hy).1
    · rw [um_var y, mem_incerta] at hy
      simpa using hy.2
    · rw [mem_X]; norm_num
    · rw [Restricao.psi, EZpos_incerta (by norm_num) (by norm_num), supZ_incerta]; norm_num
  · intro lam mu h
    have h0 : mu 0 = 0 := by
      by_contra hc
      have := h.mu_ativa 0 hc
      norm_num [A, d] at this
    have h1 : mu 1 = 0 := by
      by_contra hc
      have := h.mu_ativa 1 hc
      norm_num [A, d] at this
    have hs := h.estacionaria 0
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, h0, h1, exposicao_incerta] at hs
    norm_num [incerta, linha] at hs
    linarith

/-- Em `x = 2` a restrição `a x ≤ b`, `a ∈ [1,2]`, `b ∈ [0,1]`, falha sempre; a linha de exposição
é a média de `a`, `3/2`, e o lado direito é a média de `b`, `1/2`. -/
theorem exposicao_r : ExemploConvex.r.exposicao ![2] 0 = 3 / 2 ∧
    ExemploConvex.r.rhsExposto ![2] = 1 / 2 := by
  have hS : {u : Fin 2 → ℝ | 0 < ExemploConvex.r.Z ![2] u} =ᵐ[cubo 2] univ := by
    rw [ae_eq_univ, ← mem_ae_iff]
    filter_upwards [ae_mem_cubo] with u hu
    have h0 := (hu 0).2
    have h1 := (hu 1).1
    have : ExemploConvex.r.Z ![2] u = (1 + u 1) * 2 - u 0 := by
      simp [Restricao.Z, Restricao.coef, Restricao.rhs, ExemploConvex.r]
      norm_num
    simp only [this]
    linarith
  have hc : ∀ u : Fin 2 → ℝ, ExemploConvex.r.coef u 0 = 1 + u 1 := fun u => by
    simp [Restricao.coef, ExemploConvex.r]
    norm_num
  have hr : ∀ u : Fin 2 → ℝ, ExemploConvex.r.rhs u = u 0 := fun u => by
    simp [Restricao.rhs, ExemploConvex.r]
  constructor
  · rw [Restricao.exposicao, setIntegral_congr_set hS, setIntegral_univ]
    simp only [hc]
    rw [integral_add (integrable_const _) (integravel_cubo (by fun_prop)),
      integral_coord (k := 2) 1 (f := fun t => t) (by fun_prop), integral_id_Icc]
    simp; norm_num
  · rw [Restricao.rhsExposto, setIntegral_congr_set hS, setIntegral_univ]
    simp only [hr]
    rw [integral_coord (k := 2) 0 (f := fun t => t) (by fun_prop), integral_id_Icc]

/-- **Corte**: na mesma restrição, com meta `1/2`, o plano `x = 2` tem nota `3/8`. O corte gerado
nele é `y/2 ≤ 1/2`: todo plano que cumpre a meta tem `y ≤ 1`. O plano `y = 1` cumpre a meta com
igualdade (`superNivel_nao_trivial`), logo aqui o corte encosta no supernível. -/
theorem corte_exemplo : ∀ y ∈ ExemploConvex.r.superNivel (1 / 2), y 0 ≤ 1 := by
  intro y hy
  have h := (ExemploConvex.r.corte_global (x := ![2]) (by simp) (τ := 1 / 2) (by norm_num)
    (by rw [ExemploConvex.eta_dois]; norm_num)).1 y hy
  rw [Fin.sum_univ_one, exposicao_r.1, exposicao_r.2] at h
  norm_num [ExemploConvex.r] at h
  linarith

/-- **Nota mínima máxima**: com `Z₁ = x - U`, `Z₂ = 2 - x - V` e `X = [0,2]`, o máximo da nota
mínima é `1/4`, em `x = 1`; logo `X` não tem plano fortemente viável. -/
theorem maximin_exemplo :
    (∀ y ∈ Icc ![(0 : ℝ)] ![2], ⨅ j, (cs₁ j).eta y ≤ 1 / 4) ∧ ⨅ j, (cs₁ j).eta ![1] = 1 / 4 := by
  have hbd : ∀ y, BddBelow (range fun j => (cs₁ j).eta y) := fun y => (finite_range _).bddBelow
  constructor
  · intro y hy
    have h0 : 0 ≤ y 0 := by simpa using hy.1 0
    have h2 : y 0 ≤ 2 := by simpa using hy.2 0
    rw [um_var y]
    generalize y 0 = t at h0 h2
    rcases le_total 1 t with h | h
    · refine (ciInf_le (hbd _) 0).trans ?_
      simp only [cs₁, Matrix.cons_val_zero]
      rw [eta_linha _ _ h0 (by linarith) (by linarith)]
      have ht : 0 < 1 * t - 0 := by linarith
      rw [sub_le_comm, le_div_iff₀ ht]
      linarith
    · refine (ciInf_le (hbd _) 1).trans ?_
      simp only [cs₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eta_linha _ _ h0 (by linarith) (by linarith)]
      have ht : 0 < -1 * t - -2 := by linarith
      rw [sub_le_comm, le_div_iff₀ ht]
      linarith
  · have h : ∀ j, (cs₁ j).eta ![1] = 1 / 4 := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
        simp only [cs₁, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)] <;> norm_num
    simp only [h, ciInf_const]

end ExemploOtimo

end Hardness
