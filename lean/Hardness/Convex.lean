/-
# Convexidade do conjunto de planos com nota mínima

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`.
O ortante é `{x | ∀ i, 0 ≤ x i}`. Nenhum resultado supõe largura positiva: intervalos parados num
ponto são permitidos, como no artigo ("No nondegeneracy is assumed").
-/
import Hardness.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Quasiconvex

open MeasureTheory Set

namespace Hardness

/-! ## Colagem -/

/-- **Colagem convexa ao longo de um hiperplano** (Lema "Convex gluing along a
hyperplane"). `D` convexo, `h` afim em `D` (dito como convexa e côncava em `D`), `ψ` convexa em `D`
e `ψ ≤ 0` onde `h = 0`: então `{h ≤ 0} ∪ {ψ ≤ 0}`, dentro de `D`, é convexo. Vale em qualquer espaço
vetorial real, não só em `ℝⁿ`. -/
theorem convex_colagem {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set E} {h ψ : E → ℝ}
    (h₁ : ConvexOn ℝ D h) (h₂ : ConcaveOn ℝ D h) (hψ : ConvexOn ℝ D ψ)
    (h0 : ∀ x ∈ D, h x = 0 → ψ x ≤ 0) :
    Convex ℝ ({x ∈ D | h x ≤ 0} ∪ {x ∈ D | ψ x ≤ 0}) := by
  have afim : ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      h (a • x + b • y) = a * h x + b * h y := fun x hx y hy a b ha hb hab =>
    le_antisymm (h₁.2 hx hy ha hb hab) (h₂.2 hx hy ha hb hab)
  -- caso misto: `x` do lado protegido, `y` do lado exposto
  have misto : ∀ x ∈ D, ∀ y ∈ D, h x ≤ 0 → 0 < h y → ψ y ≤ 0 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → a • x + b • y ∈ {x ∈ D | h x ≤ 0} ∪ {x ∈ D | ψ x ≤ 0} := by
    intro x hx y hy hhx hhy hψy a b ha hb hab
    have hz : a • x + b • y ∈ D := h₁.1 hx hy ha hb hab
    by_cases hneg : h (a • x + b • y) ≤ 0
    · exact Or.inl ⟨hz, hneg⟩
    refine Or.inr ⟨hz, ?_⟩
    rw [not_le, afim x hx y hy a b ha hb hab] at hneg
    have hd : 0 < h y - h x := by linarith
    -- o ponto de cruzamento é `x₀ = s x + (1-s) y`, com `s = h y / (h y - h x)`
    obtain ⟨s, hs⟩ : ∃ s, s = h y / (h y - h x) := ⟨_, rfl⟩
    have hs0 : 0 < s := hs ▸ div_pos hhy hd
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hd]; linarith
    have hsd : s * (h y - h x) = h y := by rw [hs]; field_simp
    have has : a ≤ s := by
      by_contra hc
      have : s * (h y - h x) < a * (h y - h x) := mul_lt_mul_of_pos_right (not_le.1 hc) hd
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith
    have hx0 : s • x + (1 - s) • y ∈ D := h₁.1 hx hy hs0.le (by linarith) (by ring)
    have hψ0 : ψ (s • x + (1 - s) • y) ≤ 0 := by
      refine h0 _ hx0 ?_
      rw [afim x hx y hy s (1 - s) hs0.le (by linarith) (by ring)]
      linarith
    have ht1 : a / s ≤ 1 := (div_le_one hs0).2 has
    have ht0 : 0 ≤ a / s := div_nonneg ha hs0.le
    have hcomb : a • x + b • y = (a / s) • (s • x + (1 - s) • y) + (1 - a / s) • y := by
      rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      have e1 : a / s * s = a := by field_simp
      have e2 : a / s * (1 - s) + (1 - a / s) = b := by
        rw [mul_sub, e1, mul_one]; linarith
      rw [e1, e2]
    rw [hcomb]
    refine (hψ.2 hx0 hy ht0 (by linarith : 0 ≤ 1 - a / s) (by ring)).trans ?_
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg ht0 (neg_nonneg.2 hψ0),
      mul_nonneg (by linarith : 0 ≤ 1 - a / s) (neg_nonneg.2 hψy)]
  intro x hx y hy a b ha hb hab
  have hxD : x ∈ D := hx.elim And.left And.left
  have hyD : y ∈ D := hy.elim And.left And.left
  by_cases hhx : h x ≤ 0 <;> by_cases hhy : h y ≤ 0
  · refine Or.inl ⟨h₁.1 hxD hyD ha hb hab, ?_⟩
    rw [afim x hxD y hyD a b ha hb hab]
    nlinarith [mul_nonneg ha (neg_nonneg.2 hhx), mul_nonneg hb (neg_nonneg.2 hhy)]
  · exact misto x hxD y hyD hhx (not_le.1 hhy) (hy.resolve_left fun k => hhy k.2).2 a b ha hb hab
  · rw [add_comm]
    exact misto y hyD x hxD hhy (not_le.1 hhx) (hx.resolve_left fun k => hhx k.2).2 b a hb ha
      (by linarith)
  · exact Or.inr (hψ.convex_le 0 (hx.resolve_left fun k => hhx k.2)
      (hy.resolve_left fun k => hhy k.2) ha hb hab)

/-! ## 1. Violação média convexa, pior caso afim -/

theorem convex_ortante (n : ℕ) : Convex ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem isClosed_ortante (n : ℕ) : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

namespace Restricao

variable {n : ℕ} (c : Restricao n)

/-- Para dados fixos, `Z` é afim no plano. -/
theorem Z_comb (x y : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) (u : Fin (n + 1) → ℝ) :
    c.Z (a • x + b • y) u = a * c.Z x u + b * c.Z y u := by
  have hr : c.rhs u = a * c.rhs u + b * c.rhs u := by rw [← add_mul, hab, one_mul]
  have hs : ∑ i, c.coef u i * (a • x + b • y) i
      = a * ∑ i, c.coef u i * x i + b * ∑ i, c.coef u i * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold Z
  rw [hs]
  linarith

/-- `x ↦ Σ hi_i x_i - bLo` como função afim da mathlib. -/
noncomputable def supZAfim : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i, c.hi i • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toAffineMap
    - AffineMap.const ℝ _ c.bLo

theorem supZAfim_apply (x : Fin n → ℝ) : c.supZAfim x = c.supZ x := by
  simp [supZAfim, supZ]

@[fun_prop]
theorem continuous_supZ : Continuous c.supZ := by unfold supZ; fun_prop

@[fun_prop]
theorem continuous_beta : Continuous c.beta := by unfold beta; fun_prop

theorem supZ_comb (x y : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    c.supZ (a • x + b • y) = a * c.supZ x + b * c.supZ y := by
  rw [← Z_canto, Z_comb c x y hab, Z_canto, Z_canto]

/-- **A violação média `x ↦ E[Z(x)⁺]` é convexa em todo o `ℝⁿ`** (Lema `lem:opt-cvx`, parte (i)).
Sem hipótese: nem `x ≥ 0`, nem largura positiva. -/
theorem convexOn_EZpos : ConvexOn ℝ univ c.EZpos := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, EZpos]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((c.integravel_Zpos x).const_mul a) ((c.integravel_Zpos y).const_mul b)]
  refine integral_mono (c.integravel_Zpos _)
    (((c.integravel_Zpos x).const_mul a).add ((c.integravel_Zpos y).const_mul b)) fun u => ?_
  simp only [Z_comb c x y hab]
  refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) ?_
  exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

/-- **A violação média é contínua em todo o `ℝⁿ`** (mesma parte (i)). -/
@[fun_prop]
theorem continuous_EZpos : Continuous c.EZpos :=
  continuousOn_univ.1 (c.convexOn_EZpos.continuousOn isOpen_univ)

/-- **O pior caso é afim no ortante** (mesma parte (i)). O lado esquerdo é o
supremo de verdade, sobre a caixa de dados `(a, b)`; `supZAfim` é uma função afim da mathlib.
Fora do ortante o supremo não é essa função: veja `sup_nao_afim_fora_do_ortante`. -/
theorem sSup_caixa_eq_afim {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sSup ((fun d : (Fin n → ℝ) × ℝ => ∑ i, d.1 i * x i - d.2) '' c.caixa) = c.supZAfim x := by
  rw [(c.isGreatest_supZ_caixa hx).csSup_eq, supZAfim_apply]

/-! ## 2. Superníveis de uma restrição -/

/-- Planos `x ≥ 0` com nota ao menos `τ`: o conjunto `S_j(τ)` do artigo. -/
def superNivel (τ : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ τ ≤ c.eta x}

/-- `E[Z⁺] = 0` se e só se o pior caso é `≤ 0`, no ortante (eq. `eq:phi-zero`). -/
theorem EZpos_eq_zero_iff {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : c.EZpos x = 0 ↔ c.supZ x ≤ 0 := by
  have hb : c.supZ x ≤ 0 ↔ c.beta x = 0 := by rw [beta, max_eq_right_iff]
  constructor
  · intro h
    rw [hb, ← c.eta_eq_one_iff hx, eta, h]
    simp
  · intro h
    exact le_antisymm ((c.EZpos_le_beta hx).trans_eq (hb.1 h)) (c.EZpos_nonneg x)

/-- `η ≥ τ` equivale a `E[Z⁺] ≤ (1-τ) β`, inclusive em `β = 0` (igualdade dos conjuntos).
Só pede `τ ≤ 1`. -/
theorem le_eta_iff {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : τ ≤ 1) :
    τ ≤ c.eta x ↔ c.EZpos x ≤ (1 - τ) * c.beta x := by
  unfold eta
  split_ifs with hb
  · rw [le_sub_comm, div_le_iff₀ hb]
  · have h0 : c.beta x = 0 := le_antisymm (not_lt.1 hb) (c.beta_nonneg x)
    have := c.EZpos_le_beta hx
    simp only [h0, mul_zero] at *
    exact ⟨fun _ => this, fun _ => hτ⟩

/-- `S(τ)` pela violação média: a segunda descrição do conjunto no artigo. -/
theorem superNivel_eq {τ : ℝ} (hτ : τ ≤ 1) :
    c.superNivel τ = {x | (∀ i, 0 ≤ x i) ∧ c.EZpos x ≤ (1 - τ) * c.beta x} :=
  Set.ext fun _ => and_congr_right fun hx => c.le_eta_iff hx hτ

/-- `S(τ)` como união do lado protegido `sup Z ≤ 0` com o lado exposto `ψ ≤ 0`, onde
`ψ = E[Z⁺] - (1-τ) sup Z` (passos 3 e 4 da prova do Teorema `thm:opt-quasiconcave`). -/
theorem superNivel_eq_uniao {τ : ℝ} (hτ : τ ≤ 1) :
    c.superNivel τ = {x ∈ {x | ∀ i, 0 ≤ x i} | c.supZ x ≤ 0} ∪
      {x ∈ {x | ∀ i, 0 ≤ x i} | c.EZpos x - (1 - τ) * c.supZ x ≤ 0} := by
  rw [c.superNivel_eq hτ]
  ext x
  simp only [mem_ofPred_eq, mem_union, ← and_or_left]
  refine and_congr_right fun hx => ?_
  rcases le_total (c.supZ x) 0 with h | h
  · have hE := (c.EZpos_eq_zero_iff hx).2 h
    simp [beta, h, hE]
  · rw [beta, max_eq_left h, sub_nonpos]
    refine ⟨Or.inr, fun k => k.elim (fun k => ?_) id⟩
    have h0 := le_antisymm k h
    rw [(c.EZpos_eq_zero_iff hx).2 k, h0, mul_zero]

/-- **O conjunto de planos com nota mínima é convexo** (Teorema "Superlevel convexity,
with gluing across the strong-feasibility boundary"). Vale para todo `τ` real: para
`τ > 1` o conjunto é vazio. Inclui os planos com `β = 0`. -/
theorem convex_superNivel (τ : ℝ) : Convex ℝ (c.superNivel τ) := by
  rcases lt_or_ge 1 τ with hτ | hτ
  · have : c.superNivel τ = ∅ := by
      ext x
      simp only [superNivel, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hx => (c.eta_mem_Icc hx).2.trans_lt hτ
    rw [this]; exact convex_empty
  · rw [c.superNivel_eq_uniao hτ]
    have hD := convex_ortante n
    refine convex_colagem ⟨hD, fun x _ y _ a b _ _ hab => (c.supZ_comb x y hab).le⟩
      ⟨hD, fun x _ y _ a b _ _ hab => (c.supZ_comb x y hab).ge⟩
      ⟨hD, fun x _ y _ a b ha hb hab => ?_⟩ fun x hx h0 => ?_
    · have h1 := c.convexOn_EZpos.2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at h1 ⊢
      rw [c.supZ_comb x y hab]
      linarith
    · simp [h0, (c.EZpos_eq_zero_iff hx).2 h0.le]

/-- **O conjunto de planos com nota mínima é fechado** (mesmo teorema). Vale para todo
`τ` real. A nota em si pode saltar; o fechado sai de `E[Z⁺]` e `β`, que são contínuas. -/
theorem isClosed_superNivel (τ : ℝ) : IsClosed (c.superNivel τ) := by
  rcases lt_or_ge 1 τ with hτ | hτ
  · have : c.superNivel τ = ∅ := by
      ext x
      simp only [superNivel, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hx => (c.eta_mem_Icc hx).2.trans_lt hτ
    rw [this]; exact isClosed_empty
  · rw [c.superNivel_eq hτ]
    exact (isClosed_ortante n).inter (isClosed_le c.continuous_EZpos (by fun_prop))

/-- O mesmo teorema com a nota escrita como no artigo, `∫₀¹ P(Z ≤ αβ) dα`. -/
theorem superNivel_original (τ : ℝ) :
    Convex ℝ {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaOrig x} ∧
      IsClosed {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaOrig x} := by
  have : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ c.etaOrig x} = c.superNivel τ :=
    Set.ext fun _ => and_congr_right fun hx => by rw [c.etaOrig_eq_eta hx]
  rw [this]
  exact ⟨c.convex_superNivel τ, c.isClosed_superNivel τ⟩

/-- **A nota de uma restrição é quase-côncava no ortante**. -/
theorem quasiconcaveOn_eta : QuasiconcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} c.eta :=
  fun τ => c.convex_superNivel τ

/-- **Meta 1 é a robustez total de Soyster**: `S(1) = {x ≥ 0 : Σ hi_i x_i ≤ bLo}`. -/
theorem superNivel_um : c.superNivel 1 = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, c.hi i * x i ≤ c.bLo} := by
  rw [c.superNivel_eq le_rfl]
  refine Set.ext fun x => and_congr_right fun hx => ?_
  rw [sub_self, zero_mul, ← sub_nonpos (b := c.bLo)]
  exact (c.EZpos_nonneg x).ge_iff_eq'.trans (c.EZpos_eq_zero_iff hx)

/-! ## Conta explícita para exemplos -/

/-- Se `Z ≥ 0` em toda a caixa (o menor valor, `Σ lo_i x_i - bHi`, não é negativo),
`E[Z⁺]` é o valor de `Z` nos dados médios. -/
theorem EZpos_de_falha_certa {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : 0 ≤ ∑ i, c.lo i * x i - c.bHi) :
    c.EZpos x = ∑ i, (c.lo i + c.hi i) / 2 * x i - (c.bLo + c.bHi) / 2 := by
  have hZ : ∀ᵐ u ∂cubo (n + 1), max (c.Z x u) 0 = c.Z x u := by
    filter_upwards [ae_mem_cubo] with u hu
    refine max_eq_left (h.trans ?_)
    unfold Z coef rhs
    refine sub_le_sub (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hx i)) ?_
    · nlinarith [c.lo_le_hi i, (hu i.succ).1]
    · nlinarith [c.bLo_le_bHi, (hu 0).2]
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
  have hm : ∑ i, (c.lo i + c.hi i) / 2 * x i
      = ∑ i, c.lo i * x i + (∑ i, (c.hi i - c.lo i) * x i) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [EZpos, integral_congr_ae hZ]
  simp only [hA]
  rw [integral_add (integrable_const _) (integravel_cubo (by fun_prop)), integral_soma,
    Fin.sum_univ_succ, hm]
  simp only [A, Fin.cons_zero, Fin.cons_succ, integral_const, probReal_univ, one_smul]
  ring

/-- Nota no mesmo caso. -/
theorem eta_de_falha_certa {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : 0 ≤ ∑ i, c.lo i * x i - c.bHi) (hs : 0 < ∑ i, c.hi i * x i - c.bLo) :
    c.eta x = 1 - (∑ i, (c.lo i + c.hi i) / 2 * x i - (c.bLo + c.bHi) / 2)
      / (∑ i, c.hi i * x i - c.bLo) := by
  have hb : c.beta x = ∑ i, c.hi i * x i - c.bLo := max_eq_left hs.le
  rw [eta, hb, ite_eq_left hs, c.EZpos_de_falha_certa hx h]

theorem eta_de_protegido {x : Fin n → ℝ} (h : ∑ i, c.hi i * x i - c.bLo ≤ 0) : c.eta x = 1 := by
  have hb : c.beta x = 0 := max_eq_right h
  simp [eta, hb]

end Restricao

/-! ## 3. Várias restrições -/

section Varias

variable {m n : ℕ} (cs : Fin m → Restricao n)

/-- Planos `x ≥ 0` em que cada restrição `j` tem nota ao menos `τ j`. -/
def superNivelTodas (τ : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ j, τ j ≤ (cs j).eta x}

/-- **Uma meta por restrição: o conjunto continua convexo**. Para todo vetor `τ` real. -/
theorem convex_superNivelTodas (τ : Fin m → ℝ) : Convex ℝ (superNivelTodas cs τ) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_ortante n hx.1 hy.1 ha hb hab, fun j =>
    ((cs j).convex_superNivel (τ j) ⟨hx.1, hx.2 j⟩ ⟨hy.1, hy.2 j⟩ ha hb hab).2⟩

/-- **Uma meta por restrição: o conjunto continua fechado** (mesmo teorema). -/
theorem isClosed_superNivelTodas (τ : Fin m → ℝ) : IsClosed (superNivelTodas cs τ) := by
  have : superNivelTodas cs τ
      = {x | ∀ i, 0 ≤ x i} ∩ ⋂ j, (cs j).superNivel (τ j) := by
    ext x
    simp only [superNivelTodas, Restricao.superNivel, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, fun j => ⟨h.1, h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩
  rw [this]
  exact (isClosed_ortante n).inter (isClosed_iInter fun j => (cs j).isClosed_superNivel (τ j))

/-- **O mínimo das notas é quase-côncavo no ortante**: `{x ≥ 0 : min_j η_j(x) ≥ τ}` é
convexo para todo `τ`. Pede ao menos uma restrição, para o mínimo existir. -/
theorem quasiconcaveOn_min [Nonempty (Fin m)] :
    QuasiconcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} fun x => ⨅ j, (cs j).eta x := by
  intro τ
  have : {x ∈ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} | τ ≤ ⨅ j, (cs j).eta x}
      = superNivelTodas cs fun _ => τ :=
    Set.ext fun x => and_congr_right fun _ => le_ciInf_iff (finite_range _).bddBelow
  rw [this]
  exact convex_superNivelTodas cs _

/-- **O supernível do mínimo das notas é fechado** (mesmo teorema). -/
theorem isClosed_min [Nonempty (Fin m)] (τ : ℝ) :
    IsClosed {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ ⨅ j, (cs j).eta x} := by
  have : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ ⨅ j, (cs j).eta x}
      = superNivelTodas cs fun _ => τ :=
    Set.ext fun x => and_congr_right fun _ => le_ciInf_iff (finite_range _).bddBelow
  rw [this]
  exact isClosed_superNivelTodas cs _

end Varias

/-! ## Exemplos concretos -/

namespace ExemploConvex

/-- `a x ≤ b` com `a ∈ [1,2]` e `b ∈ [0,1]`: incerteza de verdade no coeficiente e em `b`. -/
def r : Restricao 1 where
  lo := ![1]
  hi := ![2]
  bLo := 0
  bHi := 1
  lo_le_hi i := by fin_cases i; norm_num
  bLo_le_bHi := by norm_num

theorem eta_zero : r.eta ![0] = 1 := r.eta_de_protegido (by simp [r])

theorem eta_um : r.eta ![1] = 1 / 2 := by
  rw [r.eta_de_falha_certa (by simp) (by simp [r]) (by simp [r])]
  norm_num [r]

theorem eta_dois : r.eta ![2] = 3 / 8 := by
  rw [r.eta_de_falha_certa (by simp) (by norm_num [r]) (by norm_num [r])]
  norm_num [r]

/-- **Exemplo do teorema principal**, com `τ = 1/2`: o supernível contém um plano protegido
(`x = 0`, `β = 0`) e um exposto (`x = 1`, nota exatamente `1/2`), e não contém `x = 2`. Logo não é
vazio nem o ortante todo. O segmento entre os dois primeiros só toca a fronteira `sup Z = 0` no
extremo `x = 0` (o pior caso em `t` é `2t`): este exemplo não cruza a fronteira por dentro. -/
theorem superNivel_nao_trivial :
    ![0] ∈ r.superNivel (1 / 2) ∧ r.beta ![0] = 0 ∧
    ![1] ∈ r.superNivel (1 / 2) ∧ 0 < r.beta ![1] ∧ ![2] ∉ r.superNivel (1 / 2) := by
  refine ⟨⟨by simp, by rw [eta_zero]; norm_num⟩, by simp [r, Restricao.beta, Restricao.supZ],
    ⟨by simp, by rw [eta_um]⟩, by simp [r, Restricao.beta, Restricao.supZ], fun h => ?_⟩
  have := h.2
  rw [eta_dois] at this
  norm_num at this

/-- O teorema em uso: todo `t ∈ [0,1]` tem nota ao menos `1/2`, sem calcular a integral ali. -/
example (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 / 2 ≤ r.eta ![t] := by
  have h := r.convex_superNivel (1 / 2) superNivel_nao_trivial.1 superNivel_nao_trivial.2.2.1
    (sub_nonneg.2 h1) h0 (sub_add_cancel 1 t)
  have e : (1 - t) • ![(0 : ℝ)] + t • ![1] = ![t] := by ext i; fin_cases i; simp
  rw [e] at h
  exact h.2

/-- **Fora do ortante o supremo não é a função afim**: em `x = -1`, o maior valor de `a x - b` na
caixa é `-1`, e `supZ` daria `-2`. Logo a fórmula `sup Z = supZ` não se estende a todo `x`. Não quer
dizer que falhe em todo `x` negativo: se o coeficiente da coordenada negativa tem largura zero, as
duas coincidem. Neste ponto os dois valores são negativos, e a parte positiva é a mesma. -/
theorem sup_nao_afim_fora_do_ortante :
    IsGreatest ((fun d : (Fin 1 → ℝ) × ℝ => ∑ i, d.1 i * ![(-1 : ℝ)] i - d.2) '' r.caixa) (-1) ∧
      r.supZ ![-1] = -2 := by
  refine ⟨⟨⟨(![1], 0), ⟨fun i => ?_, by simp [r]⟩, by simp⟩, ?_⟩, by simp [r, Restricao.supZ]⟩
  · fin_cases i; simp [r]
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    have h1 : 1 ≤ a 0 := by simpa [r] using (ha 0).1
    have h2 : 0 ≤ b := by simpa [r] using hb.1
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    linarith

end ExemploConvex

end Hardness
