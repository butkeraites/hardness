/-
# Monotonia da nota na largura da incerteza

Fonte: `docs/Study_of_hardness/main.tex`, Proposição `prop:monotone` e as observações seguintes;
prova no apêndice `app:proofs`.

`Centro` guarda os pontos médios e as meias larguras. `C.em s` é a restrição com as meias larguras
multiplicadas por `|s|`; para `s ≥ 0`, o caso do artigo, `|s| = s`. O módulo só serve para a função
estar definida em toda a reta.
-/
import Hardness.AxiomasContinuidade
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology

namespace Hardness

/-- Pontos médios e meias larguras (`≥ 0`) dos dados de uma restrição. -/
structure Centro (n : ℕ) where
  med : Fin n → ℝ
  meia : Fin n → ℝ
  bMed : ℝ
  bMeia : ℝ
  meia_nonneg : ∀ i, 0 ≤ meia i
  bMeia_nonneg : 0 ≤ bMeia

namespace Centro

variable {n : ℕ} (C : Centro n)

/-- A caixa com meias larguras multiplicadas por `s` (`|s|`, para valer em toda a reta). -/
def em (s : ℝ) : Restricao n where
  lo i := C.med i - |s| * C.meia i
  hi i := C.med i + |s| * C.meia i
  bLo := C.bMed - |s| * C.bMeia
  bHi := C.bMed + |s| * C.bMeia
  lo_le_hi i := by have := mul_nonneg (abs_nonneg s) (C.meia_nonneg i); linarith
  bLo_le_bHi := by have := mul_nonneg (abs_nonneg s) C.bMeia_nonneg; linarith

/-- Violação nominal `μ`. -/
def mu (x : Fin n → ℝ) : ℝ := ∑ i, C.med i * x i - C.bMed

/-- Flutuação `D` em `s = 1`. -/
def D (x : Fin n → ℝ) (u : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, C.meia i * x i * (2 * u i.succ - 1) - C.bMeia * (2 * u 0 - 1)

/-- `D̄ = sup D`. -/
def Dmax (x : Fin n → ℝ) : ℝ := ∑ i, C.meia i * x i + C.bMeia

variable {x : Fin n → ℝ}

theorem Z_em {s : ℝ} (hs : 0 ≤ s) (u) : (C.em s).Z x u = C.mu x + s * C.D x u := by
  simp only [Restricao.Z, Restricao.coef, Restricao.rhs, em, mu, D, abs_of_nonneg hs]
  have : ∑ i, (C.med i - s * C.meia i + (C.med i + s * C.meia i - (C.med i - s * C.meia i))
      * u i.succ) * x i = ∑ i, C.med i * x i +
        s * ∑ i, C.meia i * x i * (2 * u i.succ - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem supZ_em {s : ℝ} (hs : 0 ≤ s) : (C.em s).supZ x = C.mu x + s * C.Dmax x := by
  simp only [Restricao.supZ, em, mu, Dmax, abs_of_nonneg hs, add_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum, mul_assoc]
  ring

theorem Dmax_nonneg (hx : ∀ i, 0 ≤ x i) : 0 ≤ C.Dmax x :=
  add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (C.meia_nonneg i) (hx i)) C.bMeia_nonneg

theorem continuous_D : Continuous (C.D x) := by unfold D; fun_prop

theorem D_le (hx : ∀ i, 0 ≤ x i) : ∀ᵐ u ∂cubo (n + 1), C.D x u ≤ C.Dmax x := by
  filter_upwards [ae_mem_cubo] with u hu
  have h := (C.em 1).Z_le_supZ hx hu
  rw [C.Z_em zero_le_one, C.supZ_em zero_le_one] at h
  linarith

/-- `D` tem média zero, isto é, `μ = E[Z]` para todo `s ≥ 0`, como no artigo. -/
theorem media_D : ∫ u, C.D x u ∂cubo (n + 1) = 0 := by
  let a : Fin (n + 1) → ℝ := Fin.cons (-C.bMeia) fun i => C.meia i * x i
  have h : ∀ u, C.D x u = 2 * (∑ k, a k * u k) - ∑ k, a k := by
    intro u
    simp only [D, a, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sub, mul_one,
      Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    have : ∑ i, C.meia i * x i * (2 * u i.succ) = ∑ i, 2 * (C.meia i * x i * u i.succ) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  simp only [h]
  rw [integral_sub (integravel_cubo (by fun_prop)) (integrable_const _), integral_const_mul,
    integral_soma]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem genuina_em (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) {s : ℝ} (hs : 0 < s) :
    (C.em s).Genuina x := by
  refine (C.em s).genuina_of_lt hx ?_
  have h : (C.em s).infZ x = C.mu x - s * C.Dmax x := by
    simp only [Restricao.infZ, em, mu, Dmax, abs_of_pos hs, sub_mul, Finset.sum_sub_distrib,
      mul_add, Finset.mul_sum, mul_assoc]
    ring
  rw [h, C.supZ_em hs.le]
  have := mul_pos hs hD
  linarith

/-- `D < D̄` quase certamente. -/
theorem D_lt (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) :
    ∀ᵐ u ∂cubo (n + 1), C.D x u < C.Dmax x := by
  filter_upwards [C.D_le hx, (C.em 1).sem_atomo hx (C.genuina_em hx hD one_pos)
    ((C.em 1).supZ x)] with u h1 h2
  rw [C.Z_em zero_le_one, C.supZ_em zero_le_one] at h2
  exact lt_of_le_of_ne h1 fun h => h2 (by rw [h])

/-- `Z(s) ≠ 0` quase certamente, para `s > 0`, ou `s = 0` e `μ ≠ 0`. -/
theorem Z_ne (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) {s : ℝ} (hs : 0 ≤ s)
    (hb : 0 < C.mu x + s * C.Dmax x) : ∀ᵐ u ∂cubo (n + 1), C.mu x + s * C.D x u ≠ 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · refine Eventually.of_forall fun u => ?_
    simpa using hb.ne'
  · filter_upwards [(C.em s).sem_atomo hx (C.genuina_em hx hD hs) 0] with u hu
    rwa [C.Z_em hs.le] at hu

/-- `E(s) = E[(D - D̄) 1{μ + sD > 0}]`. -/
noncomputable def E (x : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∫ u, {u | 0 < C.mu x + s * C.D x u}.indicator (fun u => C.D x u - C.Dmax x) u ∂cubo (n + 1)

theorem mens (s : ℝ) : MeasurableSet {u | 0 < C.mu x + s * C.D x u} :=
  measurableSet_lt measurable_const
    (continuous_const.add (continuous_const.mul C.continuous_D)).measurable

/-- **`E(s) ≤ 0`**. -/
theorem E_nonpos (hx : ∀ i, 0 ≤ x i) (s : ℝ) : C.E x s ≤ 0 := by
  refine integral_nonpos_of_ae ?_
  filter_upwards [C.D_le hx] with u hu
  by_cases h : u ∈ {u | 0 < C.mu x + s * C.D x u}
  · rw [indicator_of_mem h]; exact sub_nonpos.2 hu
  · rw [indicator_of_notMem h]; exact le_rfl

/-- **`E(s) < 0` quando `β(s) > 0` e há alguma largura** (`prop:monotone`, parte (i)). -/
theorem E_neg (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) {s : ℝ} (hs : 0 ≤ s)
    (hb : 0 < C.mu x + s * C.Dmax x) : C.E x s < 0 := by
  have hi : Integrable ({u | 0 < C.mu x + s * C.D x u}.indicator
      fun u => C.D x u - C.Dmax x) (cubo (n + 1)) :=
    (integravel_cubo (C.continuous_D.sub continuous_const)).indicator (C.mens s)
  refine lt_of_le_of_ne (C.E_nonpos hx s) fun h0 => ?_
  have hle : 0 ≤ᵐ[cubo (n + 1)] fun u => -({u | 0 < C.mu x + s * C.D x u}.indicator
      (fun u => C.D x u - C.Dmax x) u) := by
    filter_upwards [C.D_le hx] with u hu
    by_cases h : u ∈ {u | 0 < C.mu x + s * C.D x u}
    · rw [indicator_of_mem h]; simpa using hu
    · rw [indicator_of_notMem h]; simp
  have h1 := (integral_eq_zero_iff_of_nonneg_ae hle hi.neg).1 (by
    rw [integral_neg]; unfold E at h0; rw [h0, neg_zero])
  have hpos : 0 < cubo (n + 1) {u | 0 < C.mu x + s * C.D x u} := by
    refine cubo_pos (continuous_const.add (continuous_const.mul C.continuous_D))
      (u₀ := Restricao.canto n) Restricao.canto_mem ?_
    have := (C.em s).Z_canto x
    rw [C.Z_em hs, C.supZ_em hs] at this
    rw [this]; exact hb
  refine hpos.ne' ?_
  have h2 : ∀ᵐ u ∂cubo (n + 1), ¬ 0 < C.mu x + s * C.D x u := by
    filter_upwards [h1, C.D_lt hx hD] with u hu hlt h
    have hu' : -({u | 0 < C.mu x + s * C.D x u}.indicator (fun u => C.D x u - C.Dmax x) u) = 0 := hu
    rw [indicator_of_mem (show u ∈ {u | 0 < C.mu x + s * C.D x u} from h)] at hu'
    linarith
  simpa [ae_iff] using h2

/-- `φ(s) = E[(μ + sD)⁺]`. -/
noncomputable def phi (x : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∫ u, max (C.mu x + s * C.D x u) 0 ∂cubo (n + 1)

theorem phi_deriv {s : ℝ} (hne : ∀ᵐ u ∂cubo (n + 1), C.mu x + s * C.D x u ≠ 0) :
    HasDerivAt (C.phi x)
      (∫ u, {u | 0 < C.mu x + s * C.D x u}.indicator (C.D x) u ∂cubo (n + 1)) s := by
  have hc : ∀ s : ℝ, Continuous fun u => max (C.mu x + s * C.D x u) 0 := fun s =>
    (continuous_const.add (continuous_const.mul C.continuous_D)).max continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := cubo (n + 1)) (s := univ)
    (F := fun s u => max (C.mu x + s * C.D x u) 0) (bound := fun u => |C.D x u|)
    univ_mem (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    (integravel_cubo (hc s))
    ((C.continuous_D.measurable.indicator (C.mens s)).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_) (integravel_cubo C.continuous_D.abs) ?_).2
  · refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [← abs_mul]
    congr 1; ring
  · filter_upwards [hne] with u hu
    have hl : HasDerivAt (fun s => C.mu x + s * C.D x u) (C.D x u) s := by
      simpa using ((hasDerivAt_id s).mul_const (C.D x u)).const_add (C.mu x)
    rcases lt_or_gt_of_ne hu with h | h
    · rw [indicator_of_notMem (show u ∉ {u | 0 < C.mu x + s * C.D x u} from not_lt.2 h.le)]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hl.continuousAt.eventually (gt_mem_nhds h)] with r hr
      exact max_eq_right hr.le
    · rw [indicator_of_mem (show u ∈ {u | 0 < C.mu x + s * C.D x u} from h)]
      refine hl.congr_of_eventuallyEq ?_
      filter_upwards [hl.continuousAt.eventually (lt_mem_nhds h)] with r hr
      exact max_eq_left hr.le

theorem eta_em {s : ℝ} (hs : 0 ≤ s) (hb : 0 < C.mu x + s * C.Dmax x) :
    (C.em s).eta x = 1 - C.phi x s / (C.mu x + s * C.Dmax x) := by
  have h : (C.em s).beta x = C.mu x + s * C.Dmax x := by
    rw [Restricao.beta, C.supZ_em hs, max_eq_left hb.le]
  rw [Restricao.eta, h, ite_eq_left hb, Restricao.EZpos]
  simp only [C.Z_em hs]
  rfl

/-- A conta do apêndice: `φ'β - φ D̄ = μ E`. -/
theorem numerador (s : ℝ) :
    (∫ u, {u | 0 < C.mu x + s * C.D x u}.indicator (C.D x) u ∂cubo (n + 1)) *
      (C.mu x + s * C.Dmax x) - C.phi x s * C.Dmax x = C.mu x * C.E x s := by
  have hi : Integrable ({u | 0 < C.mu x + s * C.D x u}.indicator (C.D x)) (cubo (n + 1)) :=
    (integravel_cubo C.continuous_D).indicator (C.mens s)
  have hm : Integrable (fun u => max (C.mu x + s * C.D x u) 0) (cubo (n + 1)) :=
    integravel_cubo ((continuous_const.add (continuous_const.mul C.continuous_D)).max
      continuous_const)
  rw [E, phi, ← integral_mul_const, ← integral_mul_const, ← integral_const_mul,
    ← integral_sub (hi.mul_const _) (hm.mul_const _)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases h : u ∈ {u | 0 < C.mu x + s * C.D x u}
  · have h' : 0 < C.mu x + s * C.D x u := h
    simp only [indicator_of_mem h, max_eq_left h'.le]; ring
  · have h' : C.mu x + s * C.D x u ≤ 0 := not_lt.1 h
    simp only [indicator_of_notMem h, max_eq_right h']; ring

/-- **A derivada da nota na largura** (Proposição `prop:monotone`):
`η'(s) = -μ E(s) / β(s)²` onde `β(s) > 0`. Em `s = 0` a derivada é à direita. Hipóteses do artigo:
`x ≥ 0`, `D̄ > 0`, `s ≥ 0`, `β(s) = μ + s D̄ > 0`. -/
theorem eta_deriv (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) {s : ℝ} (hs : 0 ≤ s)
    (hb : 0 < C.mu x + s * C.Dmax x) :
    HasDerivWithinAt (fun s => (C.em s).eta x)
      (-(C.mu x * C.E x s) / (C.mu x + s * C.Dmax x) ^ 2) (Ici 0) s := by
  have hl : HasDerivAt (fun s => C.mu x + s * C.Dmax x) (C.Dmax x) s := by
    simpa using ((hasDerivAt_id s).mul_const (C.Dmax x)).const_add (C.mu x)
  have h := ((C.phi_deriv (C.Z_ne hx hD hs hb)).fun_div hl hb.ne').const_sub 1
  rw [C.numerador s, ← neg_div] at h
  refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ (C.eta_em hs hb)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hl.continuousAt.eventually (lt_mem_nhds hb))] with r hr hr'
  exact C.eta_em hr hr'

/-- **O sinal da derivada é o de `μ`**. -/
theorem sinal_deriv (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) {s : ℝ} (hs : 0 ≤ s)
    (hb : 0 < C.mu x + s * C.Dmax x) :
    SignType.sign (-(C.mu x * C.E x s) / (C.mu x + s * C.Dmax x) ^ 2) =
      SignType.sign (C.mu x) := by
  have hE := C.E_neg hx hD hs hb
  have hq : 0 < (C.mu x + s * C.Dmax x) ^ 2 := by positivity
  rcases lt_trichotomy (C.mu x) 0 with h | h | h
  · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos_of_neg_of_neg h hE)) hq)]
  · simp [h]
  · rw [sign_pos h, sign_pos (div_pos (neg_pos.2 (mul_neg_of_pos_of_neg h hE)) hq)]

theorem beta_em {s : ℝ} (hs : 0 ≤ s) : (C.em s).beta x = max (C.mu x + s * C.Dmax x) 0 := by
  rw [Restricao.beta, C.supZ_em hs]

/-- **Nominal violado (`μ > 0`): a nota cresce estritamente com a largura**, em `s ≥ 0`. -/
theorem cresce (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) (hmu : 0 < C.mu x) :
    StrictMonoOn (fun s => (C.em s).eta x) (Ici 0) := by
  have hb : ∀ s ∈ Ici (0 : ℝ), 0 < C.mu x + s * C.Dmax x := fun s hs =>
    add_pos_of_pos_of_nonneg hmu (mul_nonneg hs hD.le)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s hs => (C.eta_deriv hx hD hs (hb s hs)).continuousWithinAt) fun s hs => ?_
  rw [interior_Ici] at hs
  have hs0 : (0 : ℝ) < s := hs
  rw [((C.eta_deriv hx hD hs0.le (hb s hs0.le)).hasDerivAt (Ici_mem_nhds hs0)).deriv, ← sign_eq_one_iff,
    C.sinal_deriv hx hD hs0.le (hb s hs0.le), sign_eq_one_iff]
  exact hmu

/-- **Nominal folgado (`μ < 0`): a nota cai estritamente com a largura** onde `β(s) > 0`; antes
disso ela é 1. O ponto de partida `s₁` pode ter `β = 0`. -/
theorem cai (hx : ∀ i, 0 ≤ x i) (hD : 0 < C.Dmax x) (hmu : C.mu x < 0) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁)
    (h12 : s₁ < s₂) (hb : 0 < (C.em s₂).beta x) : (C.em s₂).eta x < (C.em s₁).eta x := by
  have h2 : 0 ≤ s₂ := h1.trans h12.le
  rcases (C.em s₁).beta_nonneg x |>.lt_or_eq with hb1 | hb1
  · rw [C.beta_em h1] at hb1
    have hb1' : 0 < C.mu x + s₁ * C.Dmax x := (lt_max_iff.1 hb1).resolve_right (lt_irrefl _)
    have hpos : ∀ s ∈ Icc s₁ s₂, 0 < C.mu x + s * C.Dmax x := fun s hs => by
      have := mul_le_mul_of_nonneg_right hs.1 hD.le
      linarith
    refine strictAntiOn_of_deriv_neg (f := fun s => (C.em s).eta x) (convex_Icc s₁ s₂)
      (fun s hs => (C.eta_deriv hx hD (h1.trans hs.1) (hpos s hs)).continuousWithinAt.mono
        fun r hr => h1.trans hr.1) (fun s hs => ?_) (left_mem_Icc.2 h12.le)
      (right_mem_Icc.2 h12.le) h12
    rw [interior_Icc] at hs
    have hs0 : 0 < s := h1.trans_lt hs.1
    have hp := hpos s ⟨hs.1.le, hs.2.le⟩
    rw [((C.eta_deriv hx hD hs0.le hp).hasDerivAt (Ici_mem_nhds hs0)).deriv, ← sign_eq_neg_one_iff,
      C.sinal_deriv hx hD hs0.le hp, sign_eq_neg_one_iff]
    exact hmu
  · rw [((C.em s₁).eta_eq_one_iff hx).2 hb1.symm]
    exact lt_of_le_of_ne ((C.em s₂).eta_mem_Icc hx).2
      fun h => hb.ne' (((C.em s₂).eta_eq_one_iff hx).1 h)

/-- **Nominal no limite (`μ = 0`): a nota é constante em `s > 0`** e igual a `1 - E[D⁺]/D̄`. Em
`s = 0` não: veja `constante_falha_em_zero`. -/
theorem constante (hD : 0 < C.Dmax x) (hmu : C.mu x = 0) {s : ℝ} (hs : 0 < s) :
    (C.em s).eta x = 1 - (∫ u, max (C.D x u) 0 ∂cubo (n + 1)) / C.Dmax x := by
  have hb : 0 < C.mu x + s * C.Dmax x := by rw [hmu, zero_add]; exact mul_pos hs hD
  have h : ∀ u, max (0 + s * C.D x u) 0 = s * max (C.D x u) 0 := fun u => by
    rw [zero_add, mul_max_of_nonneg _ _ hs.le, mul_zero]
  rw [C.eta_em hs.le hb, phi, hmu]
  simp only [h]
  rw [integral_const_mul, zero_add, mul_div_mul_left _ _ hs.ne']

/-- **Se `μ ≤ 0`, alargar a incerteza não aumenta a nota**, para todo
`0 ≤ s₁ ≤ s₂`, inclusive `β = 0`, `s₁ = 0` e largura nula. -/
theorem eta_antitona (hx : ∀ i, 0 ≤ x i) (hmu : C.mu x ≤ 0) :
    AntitoneOn (fun s => (C.em s).eta x) (Ici 0) := by
  intro s₁ h1 s₂ h2 h12
  have h1 : 0 ≤ s₁ := h1
  have h2 : 0 ≤ s₂ := h2
  change (C.em s₂).eta x ≤ (C.em s₁).eta x
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases (C.em s₂).beta_nonneg x |>.lt_or_eq with hb | hb
  · have hb' : 0 < C.mu x + s₂ * C.Dmax x := by
      rw [C.beta_em h2] at hb
      exact (lt_max_iff.1 hb).resolve_right (lt_irrefl _)
    have hD : 0 < C.Dmax x := by
      refine lt_of_le_of_ne (C.Dmax_nonneg hx) fun h => ?_
      rw [← h, mul_zero] at hb'
      linarith
    rcases hmu.lt_or_eq with hmu | hmu
    · exact (C.cai hx hD hmu h1 hlt hb).le
    · rcases h1.eq_or_lt with rfl | h1
      · have : (C.em 0).beta x = 0 := by rw [C.beta_em le_rfl, hmu]; simp
        rw [((C.em 0).eta_eq_one_iff hx).2 this]
        exact ((C.em s₂).eta_mem_Icc hx).2
      · rw [C.constante hD hmu h1, C.constante hD hmu (h1.trans hlt)]
  · have hb1 : (C.em s₁).beta x = 0 := by
      rw [C.beta_em h2] at hb
      rw [C.beta_em h1]
      refine max_eq_right ((add_le_add_right ?_ _).trans (max_eq_right_iff.1 hb.symm))
      exact mul_le_mul_of_nonneg_right h12 (C.Dmax_nonneg hx)
    rw [((C.em s₁).eta_eq_one_iff hx).2 hb1]
    exact ((C.em s₂).eta_mem_Icc hx).2

end Centro

/-- **Nota ponderada: se todo `μ_j ≤ 0`, alargar a incerteza não a aumenta** (`prop:monotone`). -/
theorem etaPond_antitona {m n : ℕ} (w : Pesos m) (C : Fin m → Centro n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hmu : ∀ j, (C j).mu x ≤ 0) :
    AntitoneOn (fun s => etaPond w (fun j => (C j).em s) x) (Ici 0) := fun _ h1 _ h2 h12 =>
  Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ((C j).eta_antitona hx (hmu j) h1 h2 h12) (w.pos j).le

/-! ## Exemplos -/

/-- Uma variável, `a ∈ [m - s, m + s]`, `b = 0`; em `x = 1`, `μ = m` e `D̄ = 1`. -/
def centroUm (m : ℝ) : Centro 1 where
  med := fun _ => m
  meia := fun _ => 1
  bMed := 0
  bMeia := 0
  meia_nonneg _ := zero_le_one
  bMeia_nonneg := le_rfl

theorem centroUm_mu (m : ℝ) : (centroUm m).mu (fun _ => 1) = m := by simp [Centro.mu, centroUm]

theorem centroUm_Dmax (m : ℝ) : (centroUm m).Dmax (fun _ => 1) = 1 := by
  simp [Centro.Dmax, centroUm]

/-- As hipóteses valem: com `μ = -1` a nota cai de `s = 2` para `s = 3`; com `μ = 1` ela sobe. -/
theorem exemplos_largura :
    ((centroUm (-1)).em 3).eta (fun _ => 1) < ((centroUm (-1)).em 2).eta (fun _ => 1) ∧
    ((centroUm 1).em 2).eta (fun _ => 1) < ((centroUm 1).em 3).eta (fun _ => 1) := by
  constructor
  · refine (centroUm (-1)).cai (fun _ => zero_le_one) (by rw [centroUm_Dmax]; exact one_pos)
      (by rw [centroUm_mu]; norm_num) (by norm_num) (by norm_num) ?_
    rw [Centro.beta_em _ (by norm_num), centroUm_mu, centroUm_Dmax]
    norm_num
  · exact (centroUm 1).cresce (fun _ => zero_le_one) (by rw [centroUm_Dmax]; exact one_pos)
      (by rw [centroUm_mu]; norm_num) (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ 3 by norm_num) (by norm_num)

/-- **"Constante em `s`" é falso se `s = 0` entra** (`μ = 0` lido em `s ≥ 0`): com `Z = sU`, `U`
uniforme em `[-1,1]`, a nota é `1` em `s = 0` e menor que 1 em `s = 1`. Por isso a Proposição
`prop:monotone`, parte (iii), fala de `s > 0`, onde vale `Centro.constante`. -/
theorem constante_falha_em_zero :
    (centroUm 0).mu (fun _ => 1) = 0 ∧ ((centroUm 0).em 0).eta (fun _ => 1) = 1 ∧
      ((centroUm 0).em 1).eta (fun _ => 1) < 1 := by
  have hx : ∀ i : Fin 1, (0 : ℝ) ≤ (fun _ => 1 : Fin 1 → ℝ) i := fun _ => zero_le_one
  refine ⟨centroUm_mu 0, ?_, ?_⟩
  · rw [Restricao.eta_eq_one_iff _ hx, Centro.beta_em _ le_rfl, centroUm_mu]
    simp
  · refine lt_of_le_of_ne (Restricao.eta_mem_Icc _ hx).2 fun h => ?_
    rw [Restricao.eta_eq_one_iff _ hx, Centro.beta_em _ zero_le_one, centroUm_mu,
      centroUm_Dmax] at h
    norm_num at h

end Hardness
