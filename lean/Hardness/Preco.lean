/-
# A regra de preço: `∂c*/∂τ_j = λ_j sup Z_j(x*)`

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Teorema `thm:opt-price`.
Com as hipóteses de `kkt`, plano ótimo único e `λ` único, `c*` é diferenciável em `τ` (todas as
metas juntas). Sem a incerteza de verdade onde `sup Z_j(x*) = 0` a conclusão pode
falhar (`ContraRC.preco_falso`); com multiplicadores únicos mas vários planos ótimos, também
(`PrecoContra.lean`).

Sobre a prova: a cota superior sai de uma direção viável construída por
Farkas, e a inferior, do lagrangiano perto de `x` e da convexidade da região viável longe de `x`.
-/
import Hardness.ConvexKKT
import Hardness.ConvexCorte
import Mathlib.Analysis.Calculus.Deriv.Pi

open MeasureTheory Set Filter Topology

namespace Hardness

namespace Preco

/-- `e ↦ Σ a_i e_i`. -/
noncomputable def pl {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, a i • LinearMap.proj i

theorem pl_apply {n : ℕ} (a e : Fin n → ℝ) : pl a e = ∑ i, a i * e i := by simp [pl]

@[fun_prop]
theorem continuous_pl {n : ℕ} (a : Fin n → ℝ) : Continuous (pl a) := by
  have : (pl a : (Fin n → ℝ) → ℝ) = fun e => ∑ i, a i * e i := funext (pl_apply a)
  rw [this]; fun_prop

end Preco

open Preco

namespace Restricao

variable {n : ℕ} (c : Restricao n)

theorem psi_meta (x : Fin n → ℝ) (τ τ' : ℝ) :
    c.psi x τ' = c.psi x τ + (τ' - τ) * c.supZ x := by unfold psi; ring

/-- `ψ` abaixo da reta tangente, com erro de primeira ordem pequeno. -/
theorem psi_expansao {x : Fin n → ℝ} (hg : c.Genuina x) (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ z in 𝓝 x, c.psi z τ ≤ c.psi x τ + c.dpsi x τ (z - x) + a * ‖z - x‖ := by
  have h := (hasFDerivAt_iff_isLittleO.1 (c.hasFDerivAt_EZpos hg)).def ha
  filter_upwards [h] with z hz
  have h1 := (abs_le.1 (by simpa [Real.norm_eq_abs] using hz)).2
  have h2 : c.supZ z = c.supZ x + ∑ i, c.hi i * (z - x) i := by
    have := c.supZ_reta x (z - x) 1
    simpa using this
  have h3 : c.dpsi x τ (z - x)
      = c.exposicaoL x (z - x) - (1 - τ) * ∑ i, c.hi i * (z - x) i := by
    rw [dpsi_apply, exposicaoL_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [psi, psi, h2, h3]
  rw [← map_sub] at h1
  linarith

/-- Se `Z(x) ≤ 0` sempre e há incerteza de verdade em `x`, a chance de falha é pequena perto de `x`.
-/
theorem p_perto {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : c.supZ x ≤ 0) (hg : c.Genuina x) :
    Tendsto c.p (𝓝 x) (𝓝 0) := by
  have h : Tendsto (fun w => ∫ u, {u | 0 < c.Z w u}.indicator (fun _ => (1 : ℝ)) u ∂cubo (n + 1))
      (𝓝 x) (𝓝 (∫ _, (0 : ℝ) ∂cubo (n + 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun w =>
        (measurable_const.indicator (c.medivel_falha w)).aestronglyMeasurable)
      (Eventually.of_forall fun w => Eventually.of_forall fun u => ?_) (integrable_const _) ?_
    · by_cases h : u ∈ {u | 0 < c.Z w u} <;> simp [h]
    · filter_upwards [c.Z_ne_zero_ae hg, ae_mem_cubo] with u hu hu'
      have hlt : c.Z x u < 0 := lt_of_le_of_ne ((c.Z_le_supZ hx hu').trans hs) hu
      have hc : Continuous fun w => c.Z w u := by unfold Z; fun_prop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with w hw
      rw [indicator_of_notMem (by simpa using hw.le)]
  have e : ∀ w, ∫ u, {u | 0 < c.Z w u}.indicator (fun _ => (1 : ℝ)) u ∂cubo (n + 1) = c.p w := by
    intro w
    rw [integral_indicator (c.medivel_falha w)]
    simp [p]
  simpa [e] using h

/-- **Meta folgada continua folgada por perto**, em plano e em meta. No caso `sup Z(x) = 0` é
preciso incerteza de verdade: sem ela a nota pode saltar. -/
theorem folga_perto {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : τ < 1) (hv : τ < c.eta x)
    (hg : 0 ≤ c.supZ x → c.Genuina x) :
    ∀ᶠ q : ℝ × (Fin n → ℝ) in 𝓝 (τ, x), (∀ i, 0 ≤ q.2 i) → q.1 ≤ c.eta q.2 := by
  have h1 : ∀ᶠ q : ℝ × (Fin n → ℝ) in 𝓝 (τ, x), q.1 < 1 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds hτ)
  rcases lt_trichotomy (c.supZ x) 0 with hs | hs | hs
  · have h2 : ∀ᶠ q : ℝ × (Fin n → ℝ) in 𝓝 (τ, x), c.supZ q.2 < 0 :=
      (c.continuous_supZ.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hs)
    filter_upwards [h1, h2] with q hq1 hq2 hq
    exact c.le_eta_de_ramo hq hq1.le (Or.inl hq2.le)
  · have hp := (c.p_perto hx hs.le (hg hs.ge)).comp
      (continuous_snd.tendsto (τ, x))
    have h2 : ∀ᶠ q : ℝ × (Fin n → ℝ) in 𝓝 (τ, x), c.p q.2 < 1 - q.1 := by
      have h3 : Tendsto (fun q : ℝ × (Fin n → ℝ) => 1 - q.1) (𝓝 (τ, x)) (𝓝 (1 - τ)) :=
        (continuous_const.sub continuous_fst).tendsto _
      exact hp.eventually_lt h3 (by linarith)
    filter_upwards [h1, h2] with q hq1 hq2 hq
    refine c.le_eta_de_ramo hq hq1.le ?_
    rcases le_total (c.supZ q.2) 0 with h | h
    · exact Or.inl h
    · right
      have h4 := c.EZpos_le_supZ_mul_p hq
      have h5 := mul_le_mul_of_nonneg_left hq2.le h
      unfold psi
      linarith
  · have hψ : c.psi x τ < 0 := by
      have hbs : c.beta x = c.supZ x := max_eq_left hs.le
      rw [eta, hbs, ite_eq_left hs, lt_sub_comm, div_lt_iff₀ hs] at hv
      rw [psi]; linarith
    have hc : Continuous fun q : ℝ × (Fin n → ℝ) => c.psi q.2 q.1 := by
      unfold psi
      have := c.continuous_EZpos.comp (continuous_snd (X := ℝ))
      have := c.continuous_supZ.comp (continuous_snd (X := ℝ))
      fun_prop
    filter_upwards [h1, hc.continuousAt.eventually (gt_mem_nhds hψ)] with q hq1 hq2 hq
    exact c.le_eta_de_ramo hq hq1.le (Or.inr hq2.le)

end Restricao

variable {k m n : ℕ} {cs : Fin m → Restricao n} {A : Fin k → Fin n → ℝ} {d : Fin k → ℝ}
  {v : Fin n → ℝ} {τ : Fin m → ℝ} {x : Fin n → ℝ} {lam : Fin m → ℝ} {mu : Fin k → ℝ}

/-- As hipóteses de `kkt`, reunidas: `X = {A x ≤ d}` no ortante, `τ ∈ [0,1)`, `x`
ótimo, ponto estrito, e incerteza de verdade em `x` onde `sup Z_j(x) ≥ 0`. -/
structure OtimoRegularCorrigido (cs : Fin m → Restricao n) (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (v : Fin n → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) : Prop where
  ortante : ∀ y ∈ poliedro A d, ∀ i, 0 ≤ y i
  meta_mem : ∀ j, τ j ∈ Ico (0 : ℝ) 1
  otimo : Otimo cs (poliedro A d) v τ x
  estrito : PontoEstrito cs (poliedro A d) τ
  genuina : ∀ j, 0 ≤ (cs j).supZ x → (cs j).Genuina x

/-- É mais forte que `OtimoRegular`, que só pede incerteza nas restrições ativas. -/
theorem OtimoRegularCorrigido.regular (h : OtimoRegularCorrigido cs A d v τ x) :
    OtimoRegular cs A d v τ x :=
  ⟨h.ortante, h.meta_mem, h.otimo, h.estrito, fun j hj =>
    h.genuina j ((cs j).ativa (h.meta_mem j).2 hj).1.le⟩

theorem OtimoRegularCorrigido.existe (h : OtimoRegularCorrigido cs A d v τ x) :
    ∃ lam mu, Multiplicadores cs A d v τ x lam mu :=
  kkt cs A d v τ x h.ortante h.meta_mem h.otimo h.estrito h.genuina

/-! ## Multiplicadores como identidade entre funcionais -/

theorem Multiplicadores.funcional (h : Multiplicadores cs A d v τ x lam mu) (e : Fin n → ℝ) :
    pl v e = -∑ j, lam j * (cs j).dpsi x (τ j) e - ∑ l, mu l * pl (A l) e := by
  have h1 : pl v e = ∑ i, (∑ j, -(lam j * (((cs j).exposicao x i - (1 - τ j) * (cs j).hi i) * e i))
      - ∑ l, mu l * (A l i * e i)) := by
    rw [pl_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.estacionaria i, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (f := fun i l => mu l * (A l i * e i))]
  simp only [pl_apply, Restricao.dpsi_apply, Finset.mul_sum, Finset.sum_neg_distrib]

theorem multiplicadores_de_funcional (h1 : ∀ j, 0 ≤ lam j)
    (h2 : ∀ j, lam j ≠ 0 → (cs j).eta x = τ j) (h3 : ∀ l, 0 ≤ mu l)
    (h4 : ∀ l, mu l ≠ 0 → ∑ i, A l i * x i = d l)
    (h : ∀ e, pl v e = -∑ j, lam j * (cs j).dpsi x (τ j) e - ∑ l, mu l * pl (A l) e) :
    Multiplicadores cs A d v τ x lam mu := by
  classical
  refine ⟨h1, h2, h3, h4, fun i => ?_⟩
  have := h (Pi.single i 1)
  simp only [pl_apply, Restricao.dpsi_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Dualidade linear no ponto ótimo.** Se `λ` é único, para qualquer lado direito `r` há uma
direção `e` que respeita as linhas ativas de `X`, tem `∇ψ_j · e ≤ r_j` nas metas ativas e custa no
máximo `-Σ λ_j r_j`. -/
theorem direcao_dual (hm : Multiplicadores cs A d v τ x lam mu)
    (hu : ∀ lam' mu', Multiplicadores cs A d v τ x lam' mu' → lam' = lam) (r : Fin m → ℝ) :
    ∃ e, (∀ l, ∑ i, A l i * x i = d l → pl (A l) e ≤ 0) ∧
      (∀ j, (cs j).eta x = τ j → (cs j).dpsi x (τ j) e ≤ r j) ∧ pl v e ≤ -∑ j, lam j * r j := by
  classical
  by_contra hc
  push Not at hc
  let a : (Fin m ⊕ Fin k) ⊕ Unit → ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ := Sum.elim (Sum.elim
    (fun j => if (cs j).eta x = τ j then
      (cs j).dpsi x (τ j) ∘ₗ LinearMap.fst ℝ _ ℝ - r j • LinearMap.snd ℝ (Fin n → ℝ) ℝ else 0)
    (fun l => if ∑ i, A l i * x i = d l then pl (A l) ∘ₗ LinearMap.fst ℝ _ ℝ else 0))
    (fun _ => pl v ∘ₗ LinearMap.fst ℝ _ ℝ + (∑ j, lam j * r j) • LinearMap.snd ℝ (Fin n → ℝ) ℝ)
  obtain ⟨R, hR, hrep⟩ := farkas Finset.univ a (LinearMap.snd ℝ (Fin n → ℝ) ℝ) fun q hq => by
    obtain ⟨e, s⟩ := q
    by_contra hs
    have hs : 0 < s := not_le.1 hs
    have hsi := inv_pos.2 hs
    have h1 := hc (s⁻¹ • e) (fun l hl => ?_) fun j hj => ?_
    · have := hq (Sum.inr ()) (Finset.mem_univ _)
      simp only [a, Sum.elim_inr, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul] at this
      rw [map_smul, smul_eq_mul] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hs
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h2
      linarith
    · have := hq (Sum.inl (Sum.inr l)) (Finset.mem_univ _)
      simp only [a, Sum.elim_inl, Sum.elim_inr, hl, ite_true, LinearMap.comp_apply,
        LinearMap.fst_apply] at this
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hsi.le this
    · have := hq (Sum.inl (Sum.inl j)) (Finset.mem_univ _)
      simp only [a, Sum.elim_inl, hj, ite_true, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul] at this
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hs]
      linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = R (Sum.inr ()) := ⟨_, rfl⟩
  have hρ : 0 ≤ ρ := hρdef ▸ hR _
  let lam' : Fin m → ℝ := fun j => if (cs j).eta x = τ j then R (Sum.inl (Sum.inl j)) else 0
  let mu' : Fin k → ℝ := fun l => if ∑ i, A l i * x i = d l then R (Sum.inl (Sum.inr l)) else 0
  have hrep' : ∀ (e : Fin n → ℝ) (s : ℝ), s = ∑ j, lam' j * ((cs j).dpsi x (τ j) e - r j * s)
      + ∑ l, mu' l * pl (A l) e + ρ * (pl v e + (∑ j, lam j * r j) * s) := by
    intro e s
    have h := hrep (e, s)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [LinearMap.snd_apply, Finset.univ_unique, Finset.sum_singleton] at h
    refine h.trans ?_
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [a, lam', Sum.elim_inl]
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp only [a, mu', Sum.elim_inl, Sum.elim_inr]
        split_ifs <;> simp
    · simp [a, hρdef]
  have hρ1 : 0 < 1 + ρ := by linarith
  -- a média entre `λ` e a nova solução também é multiplicador; pela unicidade é `λ`
  have hnovo : Multiplicadores cs A d v τ x (fun j => (lam j + lam' j) / (1 + ρ))
      (fun l => (mu l + mu' l) / (1 + ρ)) := by
    have hl' : ∀ j, 0 ≤ lam' j := fun j => by simp only [lam']; split_ifs; exacts [hR _, le_rfl]
    have hm' : ∀ l, 0 ≤ mu' l := fun l => by simp only [mu']; split_ifs; exacts [hR _, le_rfl]
    refine multiplicadores_de_funcional
      (fun j => div_nonneg (add_nonneg (hm.lam_nonneg j) (hl' j)) hρ1.le) (fun j hj => ?_)
      (fun l => div_nonneg (add_nonneg (hm.mu_nonneg l) (hm' l)) hρ1.le) (fun l hl => ?_) fun e => ?_
    · by_contra hne
      have h1 : lam j = 0 := by by_contra h; exact hne (hm.lam_ativa j h)
      exact hj (by simp [h1, lam', hne])
    · by_contra hne
      have h1 : mu l = 0 := by by_contra h; exact hne (hm.mu_ativa l h)
      exact hl (by simp [h1, mu', hne])
    · have h1 := hm.funcional e
      have h2 := hrep' e 0
      simp only [mul_zero, sub_zero, add_zero] at h2
      have e1 : ∑ j, (lam j + lam' j) / (1 + ρ) * (cs j).dpsi x (τ j) e
          = (∑ j, lam j * (cs j).dpsi x (τ j) e + ∑ j, lam' j * (cs j).dpsi x (τ j) e) / (1 + ρ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ l, (mu l + mu' l) / (1 + ρ) * pl (A l) e
          = (∑ l, mu l * pl (A l) e + ∑ l, mu' l * pl (A l) e) / (1 + ρ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e1, e2, ← neg_div, ← sub_div, eq_div_iff hρ1.ne']
      linarith
  have hlam : ∀ j, lam' j = ρ * lam j := fun j => by
    have := congrFun (hu _ _ hnovo) j
    rw [div_eq_iff hρ1.ne'] at this
    linarith
  have h := hrep' 0 1
  simp only [map_zero, zero_sub, mul_one, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    hlam] at h
  have e3 : ∑ j, ρ * lam j * -r j = -(ρ * ∑ j, lam j * r j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3] at h
  linarith

/-! ## Cota superior -/

/-- **Lado que sai de graça.** Com `λ` único, mas sem pedir que o plano ótimo seja único: perto de
`τ`, há planos viáveis para `τ'`, tão perto de `x` quanto se queira, com custo no máximo
`c*(τ) + Σ λ_j (τ'_j - τ_j) sup Z_j(x) + ε ‖τ' - τ‖`. -/
theorem plano_barato (h : OtimoRegularCorrigido cs A d v τ x)
    (hm : Multiplicadores cs A d v τ x lam mu)
    (hu : ∀ lam' mu', Multiplicadores cs A d v τ x lam' mu' → lam' = lam)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∀ᶠ τ' in 𝓝 τ, ∃ y ∈ viavelRC cs (poliedro A d) τ', ‖y - x‖ < ρ ∧
      pl v y ≤ pl v x + ∑ j, lam j * ((τ' j - τ j) * (cs j).supZ x) + ε * ‖τ' - τ‖ := by
  classical
  obtain ⟨⟨hxX, hx0, hxη⟩, -⟩ := h.otimo
  obtain ⟨z, hzX, hz⟩ := h.estrito
  let D := z - x
  have hDA : ∀ l, ∑ i, A l i * x i = d l → pl (A l) D ≤ 0 := fun l hl => by
    rw [map_sub, pl_apply, pl_apply, hl, sub_nonpos]; exact hzX l
  have hDψ : ∀ j, (cs j).eta x = τ j → (cs j).dpsi x (τ j) D < 0 := fun j hj =>
    (cs j).dpsi_neg_de_estrito hx0 (h.ortante z hzX) (h.meta_mem j).2 hj
      (h.genuina j ((cs j).ativa (h.meta_mem j).2 hj).1.le) (hz j)
  let g : Fin m → ℝ := fun j => (cs j).supZ x
  -- uma direção para cada meta que sobe, outra para cada meta que desce
  choose P hPA hPψ hPv using fun i : Fin m => direcao_dual hm hu fun j => if j = i then -g j else 0
  choose Q hQA hQψ hQv using fun i : Fin m => direcao_dual hm hu fun j => if j = i then g j else 0
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε / (|pl v D| + 1) := ⟨_, rfl⟩
  have hKpos : 0 < |pl v D| + 1 := by positivity
  have hε'0 : 0 < ε' := hε' ▸ div_pos hε hKpos
  let w : (Fin m → ℝ) → Fin n → ℝ := fun δ =>
    ∑ i, (max (δ i) 0 • P i + max (-δ i) 0 • Q i) + (ε' * ‖δ‖) • D
  have hwc : Continuous w := by fun_prop
  have hw0 : w 0 = 0 := by simp [w]
  have hwT : Tendsto (fun τ' => x + w (τ' - τ)) (𝓝 τ) (𝓝 x) := by
    have : Continuous fun τ' => x + w (τ' - τ) := by fun_prop
    simpa [hw0] using this.tendsto τ
  have hwL : ∀ (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) δ, L (w δ)
      = ∑ i, (max (δ i) 0 * L (P i) + max (-δ i) 0 * L (Q i)) + ε' * ‖δ‖ * L D := by
    intro L δ; simp [w]
  -- a combinação das direções reproduz `δ`
  have hcomb : ∀ (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (δ b : Fin m → ℝ), (∀ i, L (P i) ≤ b i) →
      (∀ i, L (Q i) ≤ -b i) → L (w δ) ≤ ∑ i, δ i * b i + ε' * ‖δ‖ * L D := by
    intro L δ b h1 h2
    rw [hwL]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
    have h3 := mul_le_mul_of_nonneg_left (h1 i) (le_max_right (δ i) 0)
    have h4 := mul_le_mul_of_nonneg_left (h2 i) (le_max_right (-δ i) 0)
    have h5 : max (δ i) 0 - max (-δ i) 0 = δ i := by
      rcases le_total (δ i) 0 with k | k
      · rw [max_eq_right k, max_eq_left (by linarith)]; ring
      · rw [max_eq_left k, max_eq_right (by linarith)]; ring
    calc _ ≤ max (δ i) 0 * b i + max (-δ i) 0 * -b i := add_le_add h3 h4
      _ = (max (δ i) 0 - max (-δ i) 0) * b i := by ring
      _ = δ i * b i := by rw [h5]
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ i, (‖P i‖ + ‖Q i‖) + ε' * ‖D‖ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hwn : ∀ δ, ‖w δ‖ ≤ C * ‖δ‖ := by
    intro δ
    have h1 : ‖∑ i, (max (δ i) 0 • P i + max (-δ i) 0 • Q i)‖ ≤ ∑ i, (‖P i‖ + ‖Q i‖) * ‖δ‖ := by
      refine norm_sum_le_of_le _ fun i _ => (norm_add_le _ _).trans ?_
      have hδ : |δ i| ≤ ‖δ‖ := norm_le_pi_norm δ i
      have k1 : max (δ i) 0 ≤ ‖δ‖ := max_le ((le_abs_self _).trans hδ) (norm_nonneg _)
      have k2 : max (-δ i) 0 ≤ ‖δ‖ := max_le ((neg_le_abs _).trans hδ) (norm_nonneg _)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_max_right _ _),
        Real.norm_of_nonneg (le_max_right _ _), add_mul]
      rw [mul_comm ‖P i‖, mul_comm ‖Q i‖]
      exact add_le_add (mul_le_mul_of_nonneg_right k1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right k2 (norm_nonneg _))
    have h2 : ‖(ε' * ‖δ‖) • D‖ = ε' * ‖D‖ * ‖δ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    rw [← Finset.sum_mul] at h1
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (∑ i, (‖P i‖ + ‖Q i‖)) * ‖δ‖ + ε' * ‖D‖ * ‖δ‖ := by rw [h2]; linarith
      _ ≤ C * ‖δ‖ := by rw [hC]; nlinarith [norm_nonneg δ]
  -- linhas de `X`
  have hX : ∀ᶠ τ' in 𝓝 τ, ∀ l, pl (A l) (x + w (τ' - τ)) ≤ d l := by
    refine eventually_all.2 fun l => ?_
    rcases (show pl (A l) x ≤ d l by rw [pl_apply]; exact hxX l).lt_or_eq with hlt | heq
    · exact (((continuous_pl (A l)).tendsto x).comp hwT |>.eventually (gt_mem_nhds hlt)).mono
        fun _ ht => le_of_lt ht
    · refine Eventually.of_forall fun τ' => ?_
      have hl : ∑ i, A l i * x i = d l := by rw [← pl_apply]; exact heq
      have h1 := hcomb (pl (A l)) (τ' - τ) 0 (fun i => hPA i l hl) (fun i => by
        simpa using hQA i l hl)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h1
      rw [map_add, heq]
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hε'0.le (norm_nonneg (τ' - τ))) (hDA l hl)]
  -- metas
  have hM : ∀ᶠ τ' in 𝓝 τ, ∀ j, (∀ i, 0 ≤ (x + w (τ' - τ)) i) → τ' j ≤ (cs j).eta (x + w (τ' - τ)) := by
    refine eventually_all.2 fun j => ?_
    have hτj : Tendsto (fun τ' : Fin m → ℝ => τ' j) (𝓝 τ) (𝓝 (τ j)) :=
      (continuous_apply j).tendsto τ
    rcases (hxη j).lt_or_eq with hlt | heq
    · exact (hτj.prodMk_nhds hwT).eventually
        ((cs j).folga_perto hx0 (h.meta_mem j).2 hlt (h.genuina j))
    · obtain ⟨hs, hψ0⟩ := (cs j).ativa (h.meta_mem j).2 heq.symm
      obtain ⟨κ, hκ⟩ : ∃ κ, κ = -(cs j).dpsi x (τ j) D := ⟨_, rfl⟩
      have hκ0 : 0 < κ := by rw [hκ]; linarith [hDψ j heq.symm]
      have h1 := hwT.eventually ((cs j).psi_expansao (h.genuina j hs.le) (τ j)
        (a := ε' * κ / (2 * C)) (by positivity))
      have h2 : ∀ᶠ τ' in 𝓝 τ, |(cs j).supZ (x + w (τ' - τ)) - (cs j).supZ x| < ε' * κ / 2 := by
        have := (((cs j).continuous_supZ.tendsto x).comp hwT).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < ε' * κ / 2))
        simpa [Real.dist_eq] using this
      filter_upwards [h1, h2, hτj.eventually (gt_mem_nhds (h.meta_mem j).2)] with τ' h1 h2 h3 hpos
      refine (cs j).le_eta_de_ramo hpos h3.le (Or.inr ?_)
      rw [(cs j).psi_meta _ (τ j) (τ' j)]
      rw [hψ0, add_sub_cancel_left, zero_add] at h1
      have h4 := hcomb ((cs j).dpsi x (τ j)) (τ' - τ) (fun i => if j = i then -g j else 0)
        (fun i => hPψ i j heq.symm) (fun i => (hQψ i j heq.symm).trans_eq (by split_ifs <;> simp))
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.sub_apply] at h4
      have h5 : ε' * κ / (2 * C) * ‖w (τ' - τ)‖ ≤ ε' * κ / 2 * ‖τ' - τ‖ := by
        calc _ ≤ ε' * κ / (2 * C) * (C * ‖τ' - τ‖) :=
              mul_le_mul_of_nonneg_left (hwn _) (by positivity)
          _ = _ := by field_simp
      have h6 : (τ' j - τ j) * ((cs j).supZ (x + w (τ' - τ)) - (cs j).supZ x)
          ≤ ‖τ' - τ‖ * (ε' * κ / 2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm (τ' - τ) j) h2.le (abs_nonneg _) (norm_nonneg _)
      have h7 : (cs j).dpsi x (τ j) D = -κ := by rw [hκ]; ring
      rw [h7] at h4
      simp only [g] at h4
      linarith
  have hB : ∀ᶠ τ' in 𝓝 τ, ‖x + w (τ' - τ) - x‖ < ρ := by
    have := hwT.eventually (Metric.ball_mem_nhds x hρ)
    simpa [mem_ball_iff_norm] using this
  filter_upwards [hX, hM, hB] with τ' h1 h2 h3
  have hmem : x + w (τ' - τ) ∈ poliedro A d := fun l => by rw [← pl_apply]; exact h1 l
  have hpos := h.ortante _ hmem
  refine ⟨_, ⟨hmem, hpos, fun j => h2 j hpos⟩, h3, ?_⟩
  have h4 := hcomb (pl v) (τ' - τ) (fun i => lam i * g i)
    (fun i => (hPv i).trans_eq (by simp)) (fun i => (hQv i).trans_eq (by simp))
  have h5 : ε' * ‖τ' - τ‖ * pl v D ≤ ε * ‖τ' - τ‖ := by
    have : ε' * pl v D ≤ ε := by
      rw [hε', div_mul_eq_mul_div, div_le_iff₀ hKpos]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hε.le
    nlinarith [norm_nonneg (τ' - τ)]
  have h6 : ∑ i, (τ' - τ) i * (lam i * g i) = ∑ j, lam j * ((τ' j - τ j) * (cs j).supZ x) :=
    Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, g]; ring
  rw [map_add]
  linarith

/-! ## Cota inferior -/

/-- Lagrangiano: em todo `X`, `v·x ≤ v·y + Σ λ_j ψ_j(y)`. -/
theorem lagrangiano (h : OtimoRegularCorrigido cs A d v τ x)
    (hm : Multiplicadores cs A d v τ x lam mu) {y : Fin n → ℝ} (hy : y ∈ poliedro A d) :
    pl v x ≤ pl v y + ∑ j, lam j * (cs j).psi y (τ j) := by
  have h1 := hm.funcional (y - x)
  have h2 : ∑ j, lam j * (cs j).dpsi x (τ j) (y - x) ≤ ∑ j, lam j * (cs j).psi y (τ j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hl : lam j = 0
    · simp [hl]
    · have ha := (cs j).ativa (h.meta_mem j).2 (hm.lam_ativa j hl)
      have := (cs j).dpsi_le (h.genuina j ha.1.le) (τ j) (y - x) one_pos
      rw [one_smul, add_sub_cancel, ha.2, one_mul, sub_zero] at this
      exact mul_le_mul_of_nonneg_left this (hm.lam_nonneg j)
  have h3 : ∑ l, mu l * pl (A l) (y - x) ≤ 0 := by
    refine Finset.sum_nonpos fun l _ => ?_
    by_cases hl : mu l = 0
    · simp [hl]
    · refine mul_nonpos_of_nonneg_of_nonpos (hm.mu_nonneg l) ?_
      rw [map_sub, pl_apply, pl_apply, hm.mu_ativa l hl, sub_nonpos]
      exact hy l
  rw [map_sub] at h1
  linarith

/-- Perto de `x`, o custo de todo plano viável para `τ'` respeita a reta tangente. -/
theorem cota_perto (h : OtimoRegularCorrigido cs A d v τ x)
    (hm : Multiplicadores cs A d v τ x lam mu) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ τ' : Fin m → ℝ, (∀ j, τ' j ≤ 1) → ∀ y ∈ viavelRC cs (poliedro A d) τ', ‖y - x‖ ≤ ρ →
      pl v x + ∑ j, lam j * ((τ' j - τ j) * (cs j).supZ x) - ε * ‖τ' - τ‖ ≤ pl v y := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ j, lam j ≠ 0 → 0 < (cs j).supZ y := by
    refine eventually_all.2 fun j => ?_
    by_cases hl : lam j = 0
    · simp [hl]
    · exact ((cs j).continuous_supZ.continuousAt.eventually
        (lt_mem_nhds ((cs j).ativa (h.meta_mem j).2 (hm.lam_ativa j hl)).1)).mono fun _ k _ => k
  have h2 : ∀ᶠ y in 𝓝 x, ∑ j, lam j * |(cs j).supZ y - (cs j).supZ x| < ε := by
    have hc : Continuous fun y => ∑ j, lam j * |(cs j).supZ y - (cs j).supZ x| := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h1.and h2)
  refine ⟨ρ, hρ, fun τ' hτ' y hy hyx => ?_⟩
  obtain ⟨k1, k2⟩ := hball (mem_closedBall_iff_norm.2 hyx)
  have h3 := lagrangiano h hm hy.1
  have h4 : ∑ j, lam j * (cs j).psi y (τ j) ≤ -∑ j, lam j * ((τ' j - τ j) * (cs j).supZ x)
      + ‖τ' - τ‖ * ∑ j, lam j * |(cs j).supZ y - (cs j).supZ x| := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hl : lam j = 0
    · simp [hl]
    · have h5 := ((cs j).le_eta_iff hy.2.1 (hτ' j)).1 (hy.2.2 j)
      rw [Restricao.beta, max_eq_left (k1 j hl).le] at h5
      have h6 : (cs j).psi y (τ j) ≤ -((τ' j - τ j) * (cs j).supZ y) := by
        unfold Restricao.psi; linarith
      have h7 : -((τ' j - τ j) * ((cs j).supZ y - (cs j).supZ x))
          ≤ ‖τ' - τ‖ * |(cs j).supZ y - (cs j).supZ x| := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (τ' - τ) j) (abs_nonneg _)
      have h8 := mul_le_mul_of_nonneg_left (h6.trans (by linarith :
        _ ≤ -((τ' j - τ j) * (cs j).supZ x) + ‖τ' - τ‖ * |(cs j).supZ y - (cs j).supZ x|))
        (hm.lam_nonneg j)
      refine h8.trans_eq (by ring)
  have h9 := mul_le_mul_of_nonneg_left k2.le (norm_nonneg (τ' - τ))
  linarith

/-- Longe de `x` o custo passa de `c*(τ)` por uma folga fixa. É aqui que entra o plano ótimo único.
-/
theorem cota_longe (h : OtimoRegularCorrigido cs A d v τ x)
    (hx : ∀ y, Otimo cs (poliedro A d) v τ y → y = x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s > 0, ∀ᶠ τ' in 𝓝 τ, ∀ y ∈ Metric.sphere x ρ, y ∈ viavelRC cs (poliedro A d) τ' →
      pl v x + s ≤ pl v y := by
  have key : ∀ᶠ q : ℝ × (Fin m → ℝ) in 𝓝 ((0 : ℝ), τ), ∀ y ∈ Metric.sphere x ρ,
      y ∈ viavelRC cs (poliedro A d) q.2 → pl v x + q.1 ≤ pl v y := by
    refine (isCompact_sphere x ρ).eventually_forall_of_forall_eventually fun y hy => ?_
    have hyx : y ≠ x := by
      rintro rfl
      rw [mem_sphere_iff_norm, sub_self, norm_zero] at hy
      exact hρ.ne hy
    by_cases hF : y ∈ viavelRC cs (poliedro A d) τ
    · have hlt : pl v x < pl v y := by
        by_contra hc
        refine hyx (hx y ⟨hF, fun z hz => ?_⟩)
        have := h.otimo.2 z hz
        rw [← pl_apply, ← pl_apply] at this ⊢
        exact (not_lt.1 hc).trans this
      have hc : Continuous fun q : (ℝ × (Fin m → ℝ)) × (Fin n → ℝ) => pl v q.2 - (pl v x + q.1.1) := by
        have := (continuous_pl v).comp (continuous_snd (X := ℝ × (Fin m → ℝ)))
        fun_prop
      have := hc.continuousAt (x := ((0, τ), y)) |>.eventually
        (lt_mem_nhds (a := 0) (by simpa using hlt))
      exact this.mono fun q hq _ => by linarith
    · -- fora da região viável, continua fora
      have h1 : ∀ᶠ q : (ℝ × (Fin m → ℝ)) × (Fin n → ℝ) in 𝓝 ((0, τ), y),
          q.2 ∉ viavelRC cs (poliedro A d) q.1.2 := by
        have h2 : ∀ᶠ q : (ℝ × (Fin m → ℝ)) × (Fin n → ℝ) in 𝓝 ((0, τ), y), ∀ j, q.1.2 j < 1 :=
          eventually_all.2 fun j => by
            have hc : Continuous fun q : (ℝ × (Fin m → ℝ)) × (Fin n → ℝ) => q.1.2 j := by fun_prop
            exact hc.continuousAt.eventually (gt_mem_nhds (h.meta_mem j).2)
        by_cases hyX : y ∈ poliedro A d
        · have hy0 := h.ortante y hyX
          obtain ⟨j, hj⟩ : ∃ j, ¬ τ j ≤ (cs j).eta y := by
            by_contra hc
            push Not at hc
            exact hF ⟨hyX, hy0, hc⟩
          rw [(cs j).le_eta_iff hy0 (h.meta_mem j).2.le, not_le] at hj
          have hc : Continuous fun q : (ℝ × (Fin m → ℝ)) × (Fin n → ℝ) =>
              (cs j).EZpos q.2 - (1 - q.1.2 j) * (cs j).beta q.2 := by
            have := (cs j).continuous_EZpos.comp (continuous_snd (X := ℝ × (Fin m → ℝ)))
            have := (cs j).continuous_beta.comp (continuous_snd (X := ℝ × (Fin m → ℝ)))
            fun_prop
          have h3 := hc.continuousAt (x := ((0, τ), y)) |>.eventually
            (lt_mem_nhds (a := 0) (by simpa using hj))
          filter_upwards [h2, h3] with q hq2 hq3 hq
          have := ((cs j).le_eta_iff hq.2.1 (hq2 j).le).1 (hq.2.2 j)
          linarith
        · have hcl : IsClosed (poliedro A d) := by
            simp only [poliedro, ofPred_forall]
            exact isClosed_iInter fun l => isClosed_le (by fun_prop) continuous_const
          have := (continuous_snd (X := ℝ × (Fin m → ℝ))).continuousAt (x := ((0, τ), y)) |>.eventually
            (hcl.isOpen_compl.mem_nhds hyX)
          exact this.mono fun q hq k => hq k.1
      exact h1.mono fun q hq k => absurd k hq
  obtain ⟨s, h1, h2⟩ := ((key.curry_nhds.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨s, h2, h1⟩

/-! ## A regra -/

/-- O custo em `EReal`, entre duas cotas reais. -/
theorem toReal_custo {X : Set (Fin n → ℝ)} {τ' : Fin m → ℝ} {L U : ℝ}
    (hL : ∀ y ∈ viavelRC cs X τ', L ≤ pl v y) (hU : ∃ y ∈ viavelRC cs X τ', pl v y ≤ U) :
    L ≤ (custoRC cs X v τ').toReal ∧ (custoRC cs X v τ').toReal ≤ U := by
  have h1 : (L : EReal) ≤ custoRC cs X v τ' := le_iInf₂ fun y hy => by
    rw [EReal.coe_le_coe_iff, ← pl_apply]; exact hL y hy
  have h2 : custoRC cs X v τ' ≤ (U : EReal) := by
    obtain ⟨y, hy, hyU⟩ := hU
    refine (iInf₂_le y hy).trans ?_
    rw [EReal.coe_le_coe_iff, ← pl_apply]; exact hyU
  have h3 : custoRC cs X v τ' ≠ ⊤ := fun k => by rw [k] at h2; exact absurd h2 (by simp)
  have h4 : custoRC cs X v τ' ≠ ⊥ := fun k => by rw [k] at h1; exact absurd h1 (by simp)
  rw [← EReal.coe_toReal h3 h4] at h1 h2
  exact ⟨EReal.coe_le_coe_iff.1 h1, EReal.coe_le_coe_iff.1 h2⟩

theorem custo_no_otimo (h : Otimo cs (poliedro A d) v τ x) :
    custoRC cs (poliedro A d) v τ = ((pl v x : ℝ) : EReal) := by
  refine le_antisymm ((iInf₂_le x h.1).trans_eq (by rw [pl_apply])) (le_iInf₂ fun y hy => ?_)
  rw [EReal.coe_le_coe_iff, pl_apply]
  exact h.2 y hy

/-- A derivada: `δ ↦ Σ λ_j sup Z_j(x) δ_j`. -/
noncomputable def precoL (cs : Fin m → Restricao n) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ j, (lam j * (cs j).supZ x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j

theorem precoL_apply (δ : Fin m → ℝ) :
    precoL cs x lam δ = ∑ j, lam j * (δ j * (cs j).supZ x) := by
  simp only [precoL]
  simp
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Regra de preço** (Teorema `thm:opt-price`). Sob as hipóteses de `kkt`, se o plano ótimo é
único e o vetor `λ` é único, o custo ótimo `c*` é diferenciável em `τ`, com todas as metas variando
juntas, e a derivada é `δ ↦ Σ_j λ_j sup Z_j(x) δ_j`. A incerteza de verdade é
pedida onde `sup Z_j(x) ≥ 0`; não é preciso que `μ` seja único. `X` pode ser ilimitado e `τ_j = 0`
é aceito. -/
theorem preco (h : OtimoRegularCorrigido cs A d v τ x)
    (hx : ∀ y, Otimo cs (poliedro A d) v τ y → y = x)
    (hm : Multiplicadores cs A d v τ x lam mu)
    (hu : ∀ lam' mu', Multiplicadores cs A d v τ x lam' mu' → lam' = lam) :
    HasFDerivAt (fun τ' => (custoRC cs (poliedro A d) v τ').toReal) (precoL cs x lam) τ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hperto⟩ := cota_perto h hm hε
  obtain ⟨s, hs, hlonge⟩ := cota_longe h hx hρ
  have hτ1 : ∀ᶠ τ' in 𝓝 τ, ∀ j, τ' j < 1 := eventually_all.2 fun j =>
    (continuous_apply j).continuousAt.eventually (gt_mem_nhds (h.meta_mem j).2)
  have hpeq : ∀ᶠ τ' in 𝓝 τ, precoL cs x lam (τ' - τ) + ε * ‖τ' - τ‖ < s := by
    have hc : Continuous fun τ' => precoL cs x lam (τ' - τ) + ε * ‖τ' - τ‖ := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hs))
  filter_upwards [plano_barato h hm hu hε hρ, hlonge, hτ1, hpeq] with τ' hbarato hlonge hτ1 hpeq
  obtain ⟨y, hyF, hyρ, hyv⟩ := hbarato
  have ed : precoL cs x lam (τ' - τ) = ∑ j, lam j * ((τ' j - τ j) * (cs j).supZ x) := by
    rw [precoL_apply]; rfl
  rw [← ed] at hyv
  have hinf : ∀ z ∈ viavelRC cs (poliedro A d) τ',
      pl v x + precoL cs x lam (τ' - τ) - ε * ‖τ' - τ‖ ≤ pl v z := by
    intro z hz
    rcases le_or_gt ‖z - x‖ ρ with hzρ | hzρ
    · rw [ed]; exact hperto τ' (fun j => (hτ1 j).le) z hz hzρ
    · -- o segmento de `y` a `z` cruza a esfera, e lá o custo já é alto
      have hcont : ContinuousOn (fun t : ℝ => ‖y + t • (z - y) - x‖) (Icc 0 1) := by fun_prop
      obtain ⟨t, ht, htρ⟩ := intermediate_value_Icc zero_le_one hcont
        (show ρ ∈ Icc _ _ by simpa using ⟨hyρ.le, hzρ.le⟩)
      have hq : y + t • (z - y) ∈ viavelRC cs (poliedro A d) τ' := by
        have hconv : Convex ℝ (viavelRC cs (poliedro A d) τ') := by
          refine convex_viavelRC cs _ ?_ τ'
          intro a ha b hb p q hp hq hpq l
          have h1 := mul_le_mul_of_nonneg_left (ha l) hp
          have h2 := mul_le_mul_of_nonneg_left (hb l) hq
          rw [← pl_apply] at h1 h2 ⊢
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have : d l = p * d l + q * d l := by rw [← add_mul, hpq, one_mul]
          linarith
        have := hconv hyF hz (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
        have e : (1 - t) • y + t • z = y + t • (z - y) := by module
        rwa [e] at this
      have h1 := hlonge _ (mem_sphere_iff_norm.2 htρ) hq
      rw [map_add, map_smul, map_sub, smul_eq_mul] at h1
      have h2 : pl v y < pl v x + s := by linarith
      have h3 : 0 < t * (pl v z - pl v y) := by linarith
      have h4 : 0 < pl v z - pl v y := by
        by_contra hc
        exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ht.1 (not_lt.1 hc)))
      have h5 : t * (pl v z - pl v y) ≤ pl v z - pl v y := mul_le_of_le_one_left h4.le ht.2
      have h6 := mul_nonneg hε.le (norm_nonneg (τ' - τ))
      linarith
  obtain ⟨k1, k2⟩ := toReal_custo hinf ⟨y, hyF, hyv⟩
  rw [custo_no_otimo h.otimo, EReal.toReal_coe, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Regra de preço, meta por meta**: `∂c*/∂τ_j = λ_j sup Z_j(x) ≥ 0`. -/
theorem preco_parcial (h : OtimoRegularCorrigido cs A d v τ x)
    (hx : ∀ y, Otimo cs (poliedro A d) v τ y → y = x)
    (hm : Multiplicadores cs A d v τ x lam mu)
    (hu : ∀ lam' mu', Multiplicadores cs A d v τ x lam' mu' → lam' = lam) (j : Fin m) :
    HasDerivAt (fun s => (custoRC cs (poliedro A d) v (Function.update τ j s)).toReal)
      (lam j * (cs j).supZ x) (τ j) ∧ 0 ≤ lam j * (cs j).supZ x := by
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => Function.update τ j s) (Pi.single j 1) (τ j) :=
      hasDerivAt_update τ j (τ j)
    have h2 := preco h hx hm hu
    rw [← Function.update_eq_self j τ] at h2
    have h3 := h2.comp_hasDerivAt (τ j) h1
    refine h3.congr_deriv ?_
    rw [precoL_apply]
    simp [Pi.single_apply]
  · by_cases hl : lam j = 0
    · simp [hl]
    · exact mul_nonneg (hm.lam_nonneg j)
        ((cs j).ativa (h.meta_mem j).2 (hm.lam_ativa j hl)).1.le

/-- **Só com `λ` único** (sem plano único) resta metade da regra: para todo plano ótimo `x`,
`c*(τ') ≤ c*(τ) + Σ λ_j sup Z_j(x) (τ'_j - τ_j) + o(‖τ' - τ‖)`. Em uma meta, a inclinação à direita
é no máximo `λ_j sup Z_j(x)`, e a da esquerda, no mínimo isso. -/
theorem preco_metade (h : OtimoRegularCorrigido cs A d v τ x)
    (hm : Multiplicadores cs A d v τ x lam mu)
    (hu : ∀ lam' mu', Multiplicadores cs A d v τ x lam' mu' → lam' = lam) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ' in 𝓝 τ, custoRC cs (poliedro A d) v τ' ≤
      ((pl v x + precoL cs x lam (τ' - τ) + ε * ‖τ' - τ‖ : ℝ) : EReal) := by
  filter_upwards [plano_barato h hm hu hε one_pos] with τ' ⟨y, hy, _, hyv⟩
  refine (iInf₂_le y hy).trans ?_
  rw [EReal.coe_le_coe_iff, ← pl_apply, precoL_apply]
  exact hyv

end Hardness
