/-
# A fórmula de Irwin–Hall com larguras quaisquer

Fonte: `docs/Study_of_hardness/main.tex`, eq. `cdf_irwinhall`, e
`docs/Study_of_hardness/proofs/06-irwin-hall.md`.

`U = (U_1, …, U_n)` é o ponto do cubo `[0,1]^n` com Lebesgue (`cubo n`). A prova é por indução no
número de termos, integrando uma coordenada por vez na forma com parte positiva; não separa regiões.
Largura zero é tratada junto: a soma sobre subconjuntos corre só nos termos ativos (`r i ≠ 0`).
-/
import Hardness.Basic

open MeasureTheory Set

namespace Hardness

section Definicoes

variable {ι : Type*}

/-- `Σ_{S ⊆ A} (-1)^|S| [t - r_S]₊^q`, com `r_S = Σ_{i ∈ S} r_i`. -/
noncomputable def numIH (r : ι → ℝ) (A : Finset ι) (q : ℕ) (t : ℝ) : ℝ :=
  ∑ S ∈ A.powerset, (-1) ^ S.card * max (t - ∑ i ∈ S, r i) 0 ^ q

/-- `Σ_{S ⊆ A} (-1)^|S| [t - r_S]₊^q / (q! ∏_{i ∈ A} r_i)`. -/
noncomputable def formaIH (r : ι → ℝ) (A : Finset ι) (q : ℕ) (t : ℝ) : ℝ :=
  numIH r A q t / (q.factorial * ∏ i ∈ A, r i)

/-- Os termos de largura não nula. -/
noncomputable def ativos [Fintype ι] (r : ι → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter fun i => r i ≠ 0

theorem mem_ativos [Fintype ι] {r : ι → ℝ} {i : ι} : i ∈ ativos r ↔ r i ≠ 0 := by
  simp [ativos]

theorem ativos_eq_univ [Fintype ι] {r : ι → ℝ} (h : ∀ i, r i ≠ 0) : ativos r = Finset.univ := by
  ext i; simp [mem_ativos, h i]

@[simp] theorem numIH_empty (r : ι → ℝ) (q : ℕ) (t : ℝ) : numIH r ∅ q t = max t 0 ^ q := by
  simp [numIH]

theorem numIH_insert [DecidableEq ι] (r : ι → ℝ) {A : Finset ι} {a : ι} (ha : a ∉ A) (q : ℕ)
    (t : ℝ) : numIH r (insert a A) q t = numIH r A q t - numIH r A q (t - r a) := by
  unfold numIH
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
  rw [Finset.card_insert_of_notMem haS, Finset.sum_insert haS, pow_succ, sub_sub]
  ring

theorem numIH_map {κ : Type*} (e : κ ↪ ι) (r : ι → ℝ) (A : Finset κ) (q : ℕ) (t : ℝ) :
    numIH r (A.map e) q t = numIH (fun k => r (e k)) A q t := by
  classical
  induction A using Finset.induction_on generalizing t with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.map_insert, numIH_insert r (by simpa using ha), numIH_insert _ ha, ih, ih]

theorem formaIH_map {κ : Type*} (e : κ ↪ ι) (r : ι → ℝ) (A : Finset κ) (q : ℕ) (t : ℝ) :
    formaIH r (A.map e) q t = formaIH (fun k => r (e k)) A q t := by
  rw [formaIH, formaIH, numIH_map, Finset.prod_map]

/-! ### Cálculo -/

theorem hasDerivAt_partePos {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ (q + 1)) ((q + 1) * max t 0 ^ q) t := by
  have hq0 : q ≠ 0 := by omega
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_right h.le, zero_pow hq0, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [max_eq_right (mem_Iio.1 hs).le]
  · subst h
    rw [max_self, zero_pow hq0, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Filter.Tendsto (fun s : ℝ => max s 0 ^ q) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have : Continuous fun s : ℝ => max s 0 ^ q := by fun_prop
      have h := this.tendsto 0
      simp only [max_self, zero_pow hq0] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [slope_def_field, max_self, zero_pow (by omega), sub_zero, sub_zero, eq_div_iff hs']
    rcases le_total s 0 with h | h
    · simp [max_eq_right h, hq0]
    · rw [max_eq_left h, pow_succ]
  · rw [max_eq_left h.le]
    have := hasDerivAt_pow (q + 1) t
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [max_eq_left (mem_Ioi.1 hs).le]

theorem continuous_numIH (r : ι → ℝ) (A : Finset ι) (q : ℕ) : Continuous (numIH r A q) := by
  unfold numIH; fun_prop

theorem continuous_formaIH (r : ι → ℝ) (A : Finset ι) (q : ℕ) : Continuous (formaIH r A q) :=
  (continuous_numIH r A q).div_const _

theorem hasDerivAt_numIH (r : ι → ℝ) (A : Finset ι) {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    HasDerivAt (numIH r A (q + 1)) ((q + 1) * numIH r A q t) t := by
  unfold numIH
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun S _ => ?_
  have h := ((hasDerivAt_partePos hq (t - ∑ i ∈ S, r i)).comp_sub_const t _).const_mul
    ((-1 : ℝ) ^ S.card)
  convert h using 1
  ring

/-- Derivar baixa o expoente em 1. -/
theorem hasDerivAt_formaIH (r : ι → ℝ) (A : Finset ι) {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    HasDerivAt (formaIH r A (q + 1)) (formaIH r A q t) t := by
  have h := (hasDerivAt_numIH r A hq t).div_const ((q + 1).factorial * ∏ i ∈ A, r i)
  have h1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  have h2 : formaIH r A q t =
      (q + 1) * numIH r A q t / ((q + 1).factorial * ∏ i ∈ A, r i) := by
    rw [formaIH, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc,
      mul_div_mul_left _ _ h1]
  rw [h2]
  exact h

theorem integral_formaIH (r : ι → ℝ) (A : Finset ι) {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) :
    ∫ t in a..b, formaIH r A q t = formaIH r A (q + 1) b - formaIH r A (q + 1) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_formaIH r A hq t)
    ((continuous_formaIH r A q).intervalIntegrable _ _)

/-- O passo da indução: a convolução com mais uma uniforme de largura `r a`. -/
theorem formaIH_passo [DecidableEq ι] (r : ι → ℝ) {A : Finset ι} {a : ι} (ha : a ∉ A)
    (hr : r a ≠ 0) {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    ∫ s in Icc (0 : ℝ) 1, formaIH r A q (t - r a * s) = formaIH r (insert a A) (q + 1) t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_mul (fun s => formaIH r A q s) hr, integral_formaIH r A hq]
  simp only [formaIH, numIH_insert r ha, Finset.prod_insert ha, smul_eq_mul, mul_zero, mul_one,
    sub_zero]
  rw [← sub_div, inv_mul_eq_div, div_div]
  congr 1
  ring

end Definicoes

/-! ### Indução no número de termos -/

theorem ativos_succ_zero {k : ℕ} {r : Fin (k + 1) → ℝ} (h : r 0 = 0) :
    ativos r = (ativos fun i : Fin k => r i.succ).map (Fin.succEmb k) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mem_ativos, h, Fin.succ_ne_zero]

theorem ativos_succ {k : ℕ} {r : Fin (k + 1) → ℝ} (h : r 0 ≠ 0) :
    ativos r = insert 0 ((ativos fun i : Fin k => r i.succ).map (Fin.succEmb k)) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mem_ativos, h, Fin.succ_ne_zero]

theorem zero_notMem_map {k : ℕ} (A : Finset (Fin k)) : (0 : Fin (k + 1)) ∉ A.map (Fin.succEmb k) := by
  simp [Fin.succ_ne_zero]

/-- `E[(t - Σ r_i U_i)₊]`, larguras reais quaisquer (até zero ou negativas). -/
theorem media_partePos {k : ℕ} (r : Fin k → ℝ) (t : ℝ) :
    ∫ u, max (t - ∑ i, r i * u i) 0 ∂cubo k = formaIH r (ativos r) ((ativos r).card + 1) t := by
  induction k generalizing t with
  | zero =>
    have : ativos r = ∅ := Finset.eq_empty_of_isEmpty _
    simp [this, formaIH]
  | succ k ih =>
    have hi : Integrable (fun u : Fin (k + 1) → ℝ => max (t - ∑ i, r i * u i) 0) (cubo (k + 1)) :=
      integravel_cubo (by fun_prop)
    rw [(integral_cubo_succ hi).2]
    have h1 : ∀ s : ℝ, ∫ v, max (t - ∑ i, r i * (Fin.cons s v : Fin (k + 1) → ℝ) i) 0 ∂cubo k =
        formaIH r ((ativos fun i : Fin k => r i.succ).map (Fin.succEmb k))
          ((ativos fun i : Fin k => r i.succ).card + 1) (t - r 0 * s) := by
      intro s
      rw [formaIH_map]
      simp only [Fin.coe_succEmb]
      rw [← ih]
      simp [Fin.sum_univ_succ, sub_sub]
    simp only [h1]
    by_cases h : r 0 = 0
    · rw [ativos_succ_zero h]
      simp [h]
    · rw [formaIH_passo r (zero_notMem_map _) h (by omega), ativos_succ h,
        Finset.card_insert_of_notMem (zero_notMem_map _), Finset.card_map]

/-- Uma uniforme só: `P(r U ≤ t) = ([t]₊ - [t - r]₊) / r`. -/
theorem prob_uma {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫ s in Icc (0 : ℝ) 1, (if 0 ≤ t - r * s then (1 : ℝ) else 0) = (max t 0 - max (t - r) 0) / r := by
  have hset : {s : ℝ | 0 ≤ t - r * s} = Iic (t / r) := by
    ext s
    simp [le_div_iff₀ hr, mul_comm]
  have h1 : (fun s : ℝ => if 0 ≤ t - r * s then (1 : ℝ) else 0) = (Iic (t / r)).indicator 1 := by
    ext s
    rw [← hset]; simp [indicator_apply]
  rw [h1, integral_indicator_one measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
    inter_comm, show Icc (0 : ℝ) 1 ∩ Iic (t / r) = Icc 0 (min 1 (t / r)) by ext s; simp [and_assoc],
    Real.volume_real_Icc, sub_zero, eq_div_iff hr.ne']
  rcases le_total t 0 with h | h
  · have : t / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hr.le
    rw [max_eq_right h, max_eq_right (by linarith : t - r ≤ 0),
      max_eq_right ((min_le_right _ _).trans this)]
    ring
  · have h0 : 0 ≤ t / r := by positivity
    rcases le_total t r with h' | h'
    · rw [min_eq_right ((div_le_one hr).2 h'), max_eq_left h0, max_eq_left h,
        max_eq_right (by linarith)]
      field_simp
      ring
    · rw [min_eq_left ((one_le_div hr).2 h'), max_eq_left zero_le_one, max_eq_left h,
        max_eq_left (by linarith)]
      ring

/-- `P(Σ r_i U_i ≤ t)`, larguras `≥ 0`, com pelo menos uma positiva. -/
theorem prob_soma_le {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) (hA : (ativos r).Nonempty)
    (t : ℝ) :
    (cubo k).real {u | ∑ i, r i * u i ≤ t} = formaIH r (ativos r) (ativos r).card t := by
  induction k generalizing t with
  | zero => exact absurd hA (by simp [Finset.eq_empty_of_isEmpty])
  | succ k ih =>
    have hm : ∀ {j : ℕ} (ρ : Fin j → ℝ) (t : ℝ), MeasurableSet {u : Fin j → ℝ | ∑ i, ρ i * u i ≤ t} :=
      fun ρ t => measurableSet_le (by fun_prop) measurable_const
    have hi : Integrable ({u : Fin (k + 1) → ℝ | ∑ i, r i * u i ≤ t}.indicator (1 : (Fin (k + 1) → ℝ) → ℝ))
        (cubo (k + 1)) := (integrable_const (1 : ℝ)).indicator (hm r t)
    rw [← integral_indicator_one (hm r t), (integral_cubo_succ hi).2]
    have h1 : ∀ s : ℝ, ∫ v, {u : Fin (k + 1) → ℝ | ∑ i, r i * u i ≤ t}.indicator (1 : (Fin (k + 1) → ℝ) → ℝ)
        (Fin.cons s v) ∂cubo k = (cubo k).real {v | ∑ i, r i.succ * v i ≤ t - r 0 * s} := by
      intro s
      rw [← integral_indicator_one (hm _ _)]
      congr 1
      ext v
      simp [indicator_apply, Fin.sum_univ_succ, le_sub_iff_add_le']
    simp only [h1]
    by_cases hB : (ativos fun i : Fin k => r i.succ).Nonempty
    · have h2 := ih (fun i => r i.succ) (fun i => hr _) hB
      have h3 : ∀ s, formaIH (fun i => r i.succ) (ativos fun i : Fin k => r i.succ)
          (ativos fun i : Fin k => r i.succ).card s = formaIH r ((ativos fun i : Fin k => r i.succ).map
            (Fin.succEmb k)) (ativos fun i : Fin k => r i.succ).card s := by
        intro s; rw [formaIH_map]; rfl
      simp only [h2, h3]
      by_cases h : r 0 = 0
      · rw [ativos_succ_zero h]
        simp [h]
      · rw [formaIH_passo r (zero_notMem_map _) h (Finset.card_pos.2 hB), ativos_succ h,
          Finset.card_insert_of_notMem (zero_notMem_map _), Finset.card_map]
    · have hB' := Finset.not_nonempty_iff_eq_empty.1 hB
      have h0 : ∀ i : Fin k, r i.succ = 0 := by
        intro i
        by_contra h
        exact hB ⟨i, mem_ativos.2 h⟩
      have h : r 0 ≠ 0 := by
        intro h
        rw [ativos_succ_zero h, hB'] at hA
        simp at hA
      have h4 : ∀ s : ℝ, (cubo k).real {v | ∑ i, r i.succ * v i ≤ t - r 0 * s} =
          if 0 ≤ t - r 0 * s then (1 : ℝ) else 0 := by
        intro s
        split_ifs with hs <;> simp only [h0, zero_mul, Finset.sum_const_zero, hs] <;> simp
      simp only [h4]
      rw [prob_uma (lt_of_le_of_ne (hr 0) (Ne.symm h)), ativos_succ h, hB']
      have := numIH_insert r (A := ∅) (a := 0) (by simp) 1 t
      rw [Finset.map_empty, Finset.card_insert_of_notMem (by simp), formaIH, Finset.card_empty,
        zero_add, this]
      simp

end Hardness
