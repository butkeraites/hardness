/-
# Chance de falha e nota: `p ≥ 1 - η` e `p ≥ 2 (1 - η)`

Fonte: `docs/Study_of_hardness/main.tex`, seção `sec:reading`, que usa `p_ge_min`. A prova é por
indução no número de termos, sem unimodalidade nem o teorema de Khinchin.
-/
import Hardness.Lei
import Hardness.InfZ

open MeasureTheory Set

namespace Hardness

/-- Integrando do lema do viés: `Σ a_k v_k - t/2` onde a soma fica abaixo de `t`, e 0 no resto. -/
noncomputable def vies {k : ℕ} (a : Fin k → ℝ) (t : ℝ) (v : Fin k → ℝ) : ℝ :=
  if ∑ i, a i * v i < t then ∑ i, a i * v i - t / 2 else 0

theorem integravel_vies {k : ℕ} (a : Fin k → ℝ) (t : ℝ) : Integrable (vies a t) (cubo k) := by
  have h : vies a t = {v | ∑ i, a i * v i < t}.indicator fun v => ∑ i, a i * v i - t / 2 := by
    funext v
    simp [vies, indicator_apply]
  rw [h]
  exact (integravel_cubo (by fun_prop)).indicator (measurableSet_lt (by fun_prop) measurable_const)

/-- O caso de um termo. -/
theorem vies_um {a d : ℝ} (ha : 0 ≤ a) (hd : d ≤ a) :
    IntegrableOn (fun s => if a * s < d then a * s - d / 2 else 0) (Icc 0 1) ∧
    0 ≤ ∫ s in Icc (0 : ℝ) 1, if a * s < d then a * s - d / 2 else 0 := by
  constructor
  · have h : (fun s => if a * s < d then a * s - d / 2 else 0) =
        {s | a * s < d}.indicator fun s => a * s - d / 2 := by
      funext s; simp [indicator_apply]
    rw [h]
    exact ((by fun_prop : Continuous fun s : ℝ => a * s - d / 2).continuousOn.integrableOn_compact
      isCompact_Icc).indicator (measurableSet_lt (by fun_prop) measurable_const)
  rcases le_or_gt d 0 with hd0 | hd0
  · refine setIntegral_nonneg measurableSet_Icc fun s hs => ?_
    rw [ite_eq_right (not_lt.2 (hd0.trans (mul_nonneg ha hs.1)))]
  · have ha0 : 0 < a := hd0.trans_le hd
    have hr0 : 0 ≤ d / a := (div_pos hd0 ha0).le
    have hr1 : d / a ≤ 1 := (div_le_one ha0).2 hd
    rw [integral_Icc_eq_integral_Ico,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ico 0 (d / a)) measurableSet_Ico
        (Ico_subset_Ico_right hr1)]
    · rw [setIntegral_congr_fun (g := fun s => a * s - d / 2) measurableSet_Ico,
        ← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hr0,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      · apply le_of_eq
        simp only [smul_eq_mul]
        field_simp
        ring
      · intro s hs
        have : a * s < d := by rw [mul_comm]; exact (lt_div_iff₀ ha0).1 hs.2
        simp [this]
    · rintro s ⟨hs, hs'⟩
      have : d / a ≤ s := by
        by_contra h
        exact hs' ⟨hs.1, not_le.1 h⟩
      rw [ite_eq_right]
      rw [not_lt, mul_comm]
      exact (div_le_iff₀ ha0).1 this

/-- **Lema do viés.** Se `t ≤ Σ a_k` e `Y = Σ a_k v_k`, então `E[(Y - t/2) 1{Y < t}] ≥ 0`. Quando
`P(Y < t) > 0`, isso diz que `Y`, condicionada a `Y < t`, tem média pelo menos `t/2`; quando essa
probabilidade é 0, a integral é 0 e não há média condicional. -/
theorem integral_vies_nonneg : ∀ {k : ℕ} (a : Fin k → ℝ), (∀ i, 0 ≤ a i) → ∀ t, t ≤ ∑ i, a i →
    0 ≤ ∫ v, vies a t v ∂cubo k := by
  intro k
  induction k with
  | zero =>
    intro a _ t ht
    have : t ≤ 0 := by simpa using ht
    simp [vies, not_lt.2 this]
  | succ k ih =>
    intro a ha t ht
    obtain ⟨hint, heq⟩ := integral_cubo_succ (integravel_vies a t)
    rw [heq]
    set A := ∑ i : Fin k, a i.succ with hA
    have ht' : t - A ≤ a 0 := by
      rw [Fin.sum_univ_succ] at ht; linarith
    obtain ⟨hI, hpos⟩ := vies_um (ha 0) ht'
    refine hpos.trans (setIntegral_mono_on hI hint measurableSet_Icc fun s hs => ?_)
    have h0 : 0 ≤ a 0 * s := mul_nonneg (ha 0) hs.1
    split_ifs with hlt
    · -- os outros termos nunca chegam a `t - a₀ s`
      have hae : (fun v => vies a t (Fin.cons s v)) =ᵐ[cubo k]
          fun v => (a 0 * s - t / 2) + ∑ i, a i.succ * v i := by
        filter_upwards [ae_mem_cubo] with v hv
        have hle : ∑ i, a i.succ * v i ≤ A :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (ha _) (hv i).2
        simp only [vies, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [ite_eq_left (by linarith)]; ring
      rw [integral_congr_ae hae, integral_add (integrable_const _) (integravel_cubo (by fun_prop)),
        integral_soma]
      simp only [integral_const, probReal_univ, one_smul, ← hA]
      linarith
    · refine (ih (fun i => a i.succ) (fun i => ha _) (t - a 0 * s) (by linarith)).trans ?_
      refine integral_mono (integravel_vies _ _) ?_ fun v => ?_
      · have hm : Measurable fun v : Fin k → ℝ => (Fin.cons s v : Fin (k + 1) → ℝ) := by
          refine measurable_pi_iff.2 fun i => Fin.cases ?_ (fun i => ?_) i
          · simp
          · simpa using measurable_pi_apply i
        have h : (fun v => vies a t (Fin.cons s v)) =
            {v : Fin k → ℝ | a 0 * s + ∑ i, a i.succ * v i < t}.indicator
              fun v => a 0 * s + ∑ i, a i.succ * v i - t / 2 := by
          funext v
          simp [vies, indicator_apply, Fin.sum_univ_succ]
        rw [h]
        exact (integravel_cubo (by fun_prop)).indicator
          (measurableSet_lt (by fun_prop) measurable_const)
      · simp only [vies, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        by_cases hv : ∑ i, a i.succ * v i < t - a 0 * s
        · rw [ite_eq_left hv, ite_eq_left (by linarith)]; linarith
        · rw [ite_eq_right hv, ite_eq_right (by linarith)]

namespace Restricao

variable {n : ℕ} (c : Restricao n) {x : Fin n → ℝ}

theorem mensuravel_falha (x : Fin n → ℝ) : MeasurableSet {u | 0 < c.Z x u} :=
  measurableSet_lt measurable_const (c.continuous_Z x).measurable

/-- `E[Z⁺] ≤ β p`. -/
theorem EZpos_le_beta_mul_p (hx : ∀ i, 0 ≤ x i) : c.EZpos x ≤ c.beta x * c.p x := by
  have h := integral_mono_ae (c.integravel_Zpos x)
    ((integrable_const (c.beta x)).indicator (c.mensuravel_falha x)) (by
      filter_upwards [c.ae_Z_le_beta hx] with u hu
      by_cases h : 0 < c.Z x u
      · simpa [indicator_apply, h, h.le] using hu
      · simp [h, not_lt.1 h])
  rw [integral_indicator_const _ (c.mensuravel_falha x), smul_eq_mul, mul_comm] at h
  exact h

/-- **`p ≥ 1 - η`**: a chance de falha é pelo menos o que falta para a nota 1. Vale para todo
`x ≥ 0`, inclusive `β = 0`. Decorre do Lema `lem:mvi`. -/
theorem p_ge_one_sub_eta (hx : ∀ i, 0 ≤ x i) : 1 - c.eta x ≤ c.p x := by
  unfold eta
  split_ifs with hb
  · have := (div_le_iff₀ hb).2 ((c.EZpos_le_beta_mul_p hx).trans_eq (mul_comm _ _))
    linarith
  · simpa using c.p_nonneg x

/-- Para `x ≥ 0`, `infZ` é o mínimo de fato, e é atingido. -/
theorem isLeast_infZ_caixa (hx : ∀ i, 0 ≤ x i) :
    IsLeast ((fun d : (Fin n → ℝ) × ℝ => ∑ i, d.1 i * x i - d.2) '' c.caixa) (c.infZ x) := by
  refine ⟨⟨(c.lo, c.bHi), ⟨fun i => ⟨le_rfl, c.lo_le_hi i⟩, c.bLo_le_bHi, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨d, ⟨ha, hb⟩, rfl⟩
  exact sub_le_sub (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i).1 (hx i)) hb.2

/-- A amplitude de `Z` é a soma das larguras. -/
theorem soma_larg (x : Fin n → ℝ) : ∑ k, c.larg x k = c.supZ x - c.infZ x := by
  simp only [larg, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, supZ, infZ, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- **`p ≥ 2 (1 - η)` quando algum dado da caixa satisfaz a restrição** (`min Z ≤ 0`). A
hipótese é sobre os dados. Vale para
qualquer número de termos, com larguras zero permitidas. Sem a hipótese é falso: veja
`p_ge_two_mul_falso` em `Hardness/Exemplos.lean`. -/
theorem p_ge_two_mul_of_infZ (hx : ∀ i, 0 ≤ x i) (hmin : c.infZ x ≤ 0) :
    2 * (1 - c.eta x) ≤ c.p x := by
  by_cases hb : 0 < c.beta x
  swap
  · simpa [eta, hb] using c.p_nonneg x
  have hs : c.beta x = c.supZ x := by
    rw [beta] at hb ⊢
    exact max_eq_left ((lt_max_iff.1 hb).resolve_right (lt_irrefl _)).le
  have hmS : MeasurableSet {v : Fin (n + 1) → ℝ | ∑ k, c.larg x k * v k < c.supZ x} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hle : c.supZ x ≤ ∑ k, c.larg x k := by rw [soma_larg]; linarith
  have hv := integral_vies_nonneg (c.larg x) (c.larg_nonneg hx) _ hle
  have hE : c.EZpos x = c.supZ x / 2 * c.p x - ∫ v, vies (c.larg x) (c.supZ x) v ∂cubo (n + 1) := by
    have hi : ∫ v, {v : Fin (n + 1) → ℝ | ∑ k, c.larg x k * v k < c.supZ x}.indicator
        (fun _ => c.supZ x / 2) v ∂cubo (n + 1) = c.supZ x / 2 * c.p x := by
      rw [integral_indicator_const _ hmS, smul_eq_mul, mul_comm, p_reduzida]
    rw [← hi, ← integral_sub ((integrable_const _).indicator hmS) (integravel_vies _ _),
      EZpos_reduzida]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    by_cases h : ∑ k, c.larg x k * v k < c.supZ x
    · simp only [vies, indicator_apply, mem_ofPred_eq, h, ite_true]
      rw [max_eq_left (by linarith)]; ring
    · simp only [vies, indicator_apply, mem_ofPred_eq, h, ite_false]
      rw [max_eq_right (by linarith)]; ring
  have hq : c.EZpos x / c.beta x ≤ c.p x / 2 := by
    rw [div_le_iff₀ hb, hE, hs]; linarith
  rw [eta, ite_eq_left hb]; linarith

/-- Se nenhum dado da caixa satisfaz a restrição (`min Z > 0`), a falha é certa. -/
theorem p_eq_one_of_infZ_pos (hx : ∀ i, 0 ≤ x i) (h : 0 < c.infZ x) : c.p x = 1 := by
  have hmS : MeasurableSet {v : Fin (n + 1) → ℝ | ∑ k, c.larg x k * v k < c.supZ x} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hall : ∀ᵐ v ∂cubo (n + 1), v ∈ {v | ∑ k, c.larg x k * v k < c.supZ x} := by
    filter_upwards [ae_mem_cubo] with v hv
    have h1 : ∑ k, c.larg x k * v k ≤ ∑ k, c.larg x k := Finset.sum_le_sum fun k _ =>
      mul_le_of_le_one_right (c.larg_nonneg hx k) (hv k).2
    rw [soma_larg] at h1
    exact h1.trans_lt (by linarith)
  rw [p_reduzida, measureReal_def, (mem_ae_iff_prob_eq_one hmS).1 hall, ENNReal.toReal_one]

/-- **`p ≥ 2 (1 - η)` quando a falha não é certa** (`p < 1`). -/
theorem p_ge_two_mul (hx : ∀ i, 0 ≤ x i) (hp : c.p x < 1) : 2 * (1 - c.eta x) ≤ c.p x :=
  c.p_ge_two_mul_of_infZ hx (not_lt.1 fun h => hp.ne (c.p_eq_one_of_infZ_pos hx h))

/-- **`p ≥ 2 (1 - η)` quando `η ≥ 1/2`**: a hipótese pode ser posta só na nota. -/
theorem p_ge_two_mul_of_eta (hx : ∀ i, 0 ≤ x i) (he : 1 / 2 ≤ c.eta x) :
    2 * (1 - c.eta x) ≤ c.p x := by
  rcases (c.p_le_one x).lt_or_eq with h | h
  · exact c.p_ge_two_mul hx h
  · rw [h]; linarith

/-- **Forma sem hipótese além de `x ≥ 0`**: `p ≥ min(1, 2 (1 - η))`, a desigualdade da
seção `sec:reading` do artigo. Vale também com `β = 0` e sem termo incerto. Quando há igualdade não
está provado aqui. -/
theorem p_ge_min (hx : ∀ i, 0 ≤ x i) : min 1 (2 * (1 - c.eta x)) ≤ c.p x := by
  rcases (c.p_le_one x).lt_or_eq with h | h
  · exact (min_le_right _ _).trans (c.p_ge_two_mul hx h)
  · rw [h]; exact min_le_left _ _

end Restricao

end Hardness
