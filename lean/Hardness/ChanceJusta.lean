/-
# A constante `K + 1` é a melhor possível

Quando toda largura ativa é pelo menos `β`, `p = (K+1)(1-η)` exatamente. Com `K` larguras iguais
isso acontece com a nota tão perto de 1 quanto se queira.
-/
import Hardness.Chance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set

namespace Hardness

namespace Restricao

variable {n : ℕ} (c : Restricao n) {x : Fin n → ℝ}

theorem reflete_mem {u : Fin (n + 1) → ℝ} (hu : u ∈ Icc (0 : Fin (n + 1) → ℝ) 1)
    (i : Fin (n + 1)) : reflete u i ∈ Icc (0 : ℝ) 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [reflete] using ⟨hu.1 0, hu.2 0⟩
  · have h1 := hu.1 i.succ
    have h2 := hu.2 i.succ
    simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
    simp only [reflete, Fin.cons_succ, mem_Icc]
    constructor <;> linarith

theorem reflete_reflete (u : Fin (n + 1) → ℝ) : reflete (reflete u) = u := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [reflete]

/-- Se toda largura ativa é pelo menos `β`, a cauda é uma potência exata:
`P(Z > (1-t)β) = t^K p`. -/
theorem pow_mul_p_eq (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x)
    (hl : ∀ i ∈ c.ativos x, c.beta x ≤ c.larg x i) {t : ℝ} (h0 : 0 < t) (ht1 : t ≤ 1) :
    (cubo (n + 1)).real {u | (1 - t) * c.beta x < c.Z x u} = t ^ c.K x * c.p x := by
  refine le_antisymm ?_ (c.pow_mul_p_le hx hb h0 ht1)
  have hs := c.beta_eq_supZ hb
  have hsub : {u | (1 - t) * c.beta x < c.Z x u} ∩ Icc 0 1
      ⊆ c.encolhe x t '' ({u | 0 < c.Z x u} ∩ Icc 0 1) := by
    rintro w ⟨h1, h2⟩
    have h1' : (1 - t) * c.beta x < c.Z x w := h1
    have hf : ∀ i, 0 < c.fator x t i := fun i => by unfold fator; split_ifs <;> [exact h0; simp]
    let v : Fin (n + 1) → ℝ := fun i => reflete w i / c.fator x t i
    have hv : ∀ i, v i ∈ Icc (0 : ℝ) 1 := by
      intro i
      have hr := reflete_mem h2 i
      refine ⟨div_nonneg hr.1 (hf i).le, (div_le_one (hf i)).2 ?_⟩
      unfold fator
      split_ifs with hi
      · have hpos := c.mem_ativos.1 hi
        have h3 : c.larg x i * reflete w i ≤ ∑ k, c.larg x k * reflete w k :=
          Finset.single_le_sum (f := fun k => c.larg x k * reflete w k)
            (fun k _ => mul_nonneg (c.larg_nonneg hx k) (reflete_mem h2 k).1) (Finset.mem_univ i)
        rw [c.Z_eq, ← hs] at h1'
        have h4 : t * c.beta x ≤ t * c.larg x i := mul_le_mul_of_nonneg_left (hl i hi) h0.le
        by_contra hc
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) hpos]
      · exact hr.2
    have hE : c.encolhe x t (reflete v) = w := by
      rw [← reflete_reflete (c.encolhe x t (reflete v)), ← reflete_reflete w]
      congr 1
      funext i
      rw [c.reflete_encolhe, reflete_reflete]
      exact mul_div_cancel₀ _ (hf i).ne'
    refine ⟨reflete v, ⟨?_, ?_⟩, hE⟩
    · have h5 := c.Z_encolhe hx t (reflete v)
      rw [hE] at h5
      rw [h5, hs] at h1'
      show 0 < c.Z x (reflete v)
      by_contra hc
      nlinarith [mul_nonneg h0.le (neg_nonneg.2 (not_lt.1 hc))]
    · have hv' : v ∈ Icc (0 : Fin (n + 1) → ℝ) 1 := ⟨fun i => (hv i).1, fun i => (hv i).2⟩
      exact ⟨fun i => (reflete_mem hv' i).1, fun i => (reflete_mem hv' i).2⟩
  have h := measure_mono (μ := volume) hsub
  rw [c.volume_encolhe h0.le, ← cubo_Z, ← cubo_Z] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h0.le _)] at h'

/-- **Caso de igualdade: se `β > 0` e toda largura ativa é pelo menos `β`, então
`p = (K+1)(1-η)`.** A cota de `Chance.lean` é atingida. As larguras não precisam ser iguais. -/
theorem p_eq_K (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x)
    (hl : ∀ i ∈ c.ativos x, c.beta x ≤ c.larg x i) : c.p x = (c.K x + 1) * (1 - c.eta x) := by
  have h : ∫ α in (0 : ℝ)..1, (cubo (n + 1)).real {u | α * c.beta x < c.Z x u}
      = ∫ α in (0 : ℝ)..1, (1 - α) ^ c.K x * c.p x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
    have := c.pow_mul_p_eq hx hb hl (t := 1 - α) (by linarith [hα.2]) (by linarith [hα.1])
    simpa using this
  rw [c.integral_cauda hx hb, integral_pow_mul] at h
  rw [eta, ite_eq_left hb, sub_sub_cancel, h]
  field_simp

/-- Se `β > 0`, a restrição falha com chance positiva. -/
theorem p_pos (hb : 0 < c.beta x) : 0 < c.p x := by
  have h := cubo_pos (c.continuous_Z x) canto_mem (by rwa [Z_canto, ← c.beta_eq_supZ hb])
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

/-- Cota simples por um termo só: `p ≤ β / largura`. -/
theorem p_le_div (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) {i : Fin (n + 1)}
    (hi : 0 < c.larg x i) : c.p x ≤ c.beta x / c.larg x i := by
  have hs := c.beta_eq_supZ hb
  have h1 : cubo (n + 1) {v | ∑ k, c.larg x k * v k < c.supZ x}
      ≤ cubo (n + 1) (Function.eval i ⁻¹' Iio (c.beta x / c.larg x i)) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_mem_cubo] with v hv hlt
    have hlt' : ∑ k, c.larg x k * v k < c.supZ x := hlt
    have h3 : c.larg x i * v i ≤ ∑ k, c.larg x k * v k :=
      Finset.single_le_sum (f := fun k => c.larg x k * v k)
        (fun k _ => mul_nonneg (c.larg_nonneg hx k) (hv k).1) (Finset.mem_univ i)
    have : v i < c.beta x / c.larg x i := by
      rw [lt_div_iff₀ hi, hs]
      linarith
    exact this
  have h2 := (measurePreserving_eval
    (fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Icc 0 1)) i).measure_preimage
      (s := Iio (c.beta x / c.larg x i)) measurableSet_Iio.nullMeasurableSet
  have h3 : (volume : Measure ℝ).restrict (Icc 0 1) (Iio (c.beta x / c.larg x i))
      ≤ ENNReal.ofReal (c.beta x / c.larg x i) := by
    rw [Measure.restrict_apply measurableSet_Iio]
    refine (measure_mono (t := Ico 0 (c.beta x / c.larg x i)) ?_).trans ?_
    · rintro t ⟨h1, h2⟩
      exact ⟨h2.1, h1⟩
    simp
  rw [p_reduzida]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hb.le hi.le) (h1.trans ?_)
  exact (le_of_eq h2).trans h3

end Restricao

namespace ChanceJusta

open ExemploChance

/-! ## A família com `K` larguras iguais -/

/-- `K` coeficientes em `[0, 1]` e lado direito certo `K - δ`. Em `x = (1, …, 1)`, `β = δ`. -/
def casoIgual (K : ℕ) (δ : ℝ) : Restricao K where
  lo _ := 0
  hi _ := 1
  bLo := K - δ
  bHi := K - δ
  lo_le_hi _ := zero_le_one
  bLo_le_bHi := le_rfl

section Familia

variable {K : ℕ} {δ : ℝ}

theorem uns_nn (i : Fin K) : (0 : ℝ) ≤ (fun _ => 1 : Fin K → ℝ) i := zero_le_one

theorem casoIgual_larg (i : Fin K) : (casoIgual K δ).larg (fun _ => 1) i.succ = 1 := by
  simp [Restricao.larg, casoIgual]

theorem casoIgual_beta (hδ : 0 ≤ δ) : (casoIgual K δ).beta (fun _ => 1) = δ := by
  simp [Restricao.beta, Restricao.supZ, casoIgual, hδ]

theorem casoIgual_K : (casoIgual K δ).K (fun _ => 1) = K := by
  have : (casoIgual K δ).ativos (fun _ => 1) = Finset.univ.map (Fin.succEmb K) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Restricao.zero_mem_ativos, casoIgual]
    · simp [Restricao.succ_mem_ativos _ uns_nn, casoIgual]
  simp [Restricao.K, this]

theorem casoIgual_largo (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ i ∈ (casoIgual K δ).ativos (fun _ => 1),
      (casoIgual K δ).beta (fun _ => 1) ≤ (casoIgual K δ).larg (fun _ => 1) i := by
  rw [casoIgual_beta hδ]
  refine Fin.cases ?_ fun i _ => ?_
  · simp [Restricao.zero_mem_ativos, casoIgual]
  · rwa [casoIgual_larg]

theorem casoIgual_eta (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (casoIgual K δ).p (fun _ => 1) = (K + 1) * (1 - (casoIgual K δ).eta (fun _ => 1)) := by
  have := (casoIgual K δ).p_eq_K uns_nn (by rwa [casoIgual_beta h0.le]) (casoIgual_largo h0.le h1)
  rwa [casoIgual_K] at this

/-- Nesta família a chance de falha é `δ^K` vezes a chance no caso `δ = 1`. -/
theorem casoIgual_p (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (casoIgual K δ).p (fun _ => 1) = δ ^ K * (casoIgual K 1).p (fun _ => 1) := by
  have h := (casoIgual K 1).pow_mul_p_eq (x := fun _ => 1) uns_nn
    (by rw [casoIgual_beta zero_le_one]; exact one_pos) (casoIgual_largo zero_le_one le_rfl) h0 h1
  rw [casoIgual_K, casoIgual_beta zero_le_one] at h
  rw [← h, Restricao.p]
  congr 1
  ext u
  have : (casoIgual K 1).Z (fun _ => 1) u = (casoIgual K δ).Z (fun _ => 1) u + (1 - δ) := by
    simp [Restricao.Z, Restricao.coef, Restricao.rhs, casoIgual]; ring
  simp only [mem_ofPred_eq, this, mul_one]
  constructor <;> intro h <;> linarith

end Familia

/-- **A constante `K + 1` é a melhor possível, mesmo com a nota perto de 1.**

Para todo `K ≥ 1` e todo `δ > 0` existe uma restrição com exatamente `K` termos incertos, todos de
largura 1, com `1 - δ < η < 1` e `p = (K+1)(1-η)`. Logo, para `C < K+1`, a desigualdade
`p ≤ C (1-η)` é falsa nesse caso. -/
theorem constante_otima {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : Restricao K) (x : Fin K → ℝ), (∀ i, 0 ≤ x i) ∧ 0 < c.beta x ∧ c.K x = K ∧
      (∀ i ∈ c.ativos x, c.larg x i = 1) ∧ 1 - δ < c.eta x ∧ c.eta x < 1 ∧
      c.p x = (K + 1) * (1 - c.eta x) ∧ ∀ C : ℝ, C < K + 1 → C * (1 - c.eta x) < c.p x := by
  let d := min δ 1
  have hd0 : 0 < d := lt_min hδ one_pos
  have hb : (casoIgual K d).beta (fun _ => 1) = d := casoIgual_beta hd0.le
  have he := casoIgual_eta (K := K) hd0 (min_le_right _ _)
  have hp := (casoIgual K d).p_pos (x := fun _ => 1) (by rwa [hb])
  have hle := (casoIgual K d).p_le_div (x := fun _ => 1) uns_nn (by rwa [hb])
    (i := Fin.succ ⟨0, hK⟩) (by rw [casoIgual_larg]; exact one_pos)
  rw [casoIgual_larg, hb, div_one] at hle
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : 0 < 1 - (casoIgual K d).eta (fun _ => 1) := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  refine ⟨casoIgual K d, fun _ => 1, uns_nn, by rwa [hb], casoIgual_K, ?_, ?_, by linarith, he, ?_⟩
  · refine Fin.cases ?_ fun i _ => casoIgual_larg i
    simp [Restricao.zero_mem_ativos, casoIgual]
  · have := min_le_left δ 1
    nlinarith
  · intro C hC
    rw [he]
    exact mul_lt_mul_of_pos_right hC hq

/-- **O limiar `1 - ε/(K+1)` da regra de segurança não pode ser reduzido para `ε` pequeno.**

Para todo `K ≥ 1` há `ε₀ > 0` tal que, para `0 ≤ ε < ε₀`, qualquer limiar `τ < 1 - ε/(K+1)` deixa
passar uma restrição com `K` termos incertos, `η ≥ τ` e `p > ε`. O enunciado só afirma que `ε₀`
existe, sem dar o valor. -/
theorem limiar_otimo {K : ℕ} (hK : 1 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ → ∀ τ : ℝ, τ < 1 - ε / (K + 1) →
      ∃ (c : Restricao K) (x : Fin K → ℝ),
        (∀ i, 0 ≤ x i) ∧ c.K x = K ∧ τ ≤ c.eta x ∧ ε < c.p x := by
  refine ⟨(casoIgual K 1).p (fun _ => 1), (casoIgual K 1).p_pos (by
    rw [casoIgual_beta zero_le_one]; exact one_pos), fun ε hε0 hε τ hτ => ?_⟩
  set P := (casoIgual K 1).p (fun _ => 1)
  have hP : 0 < P := hε0.trans_lt hε
  have hk : (0 : ℝ) < K + 1 := by positivity
  have hτ' : ε < (1 - τ) * (K + 1) := by
    rw [← div_lt_iff₀ hk]; linarith
  obtain ⟨e, he1, he2⟩ := exists_between (lt_min hε hτ')
  have he0 : 0 < e := hε0.trans_lt he1
  have hr0 : 0 < e / P := div_pos he0 hP
  have hr1 : e / P ≤ 1 := (div_le_one hP).2 (he2.le.trans (min_le_left _ _))
  let d := (e / P) ^ ((K : ℝ)⁻¹)
  have hd0 : 0 < d := Real.rpow_pos_of_pos hr0 _
  have hd1 : d ≤ 1 := Real.rpow_le_one hr0.le hr1 (by positivity)
  have hdK : d ^ K = e / P := Real.rpow_inv_natCast_pow hr0.le (by omega)
  have hp : (casoIgual K d).p (fun _ => 1) = e := by
    rw [casoIgual_p hd0 hd1, hdK, div_mul_cancel₀ _ hP.ne']
  refine ⟨casoIgual K d, fun _ => 1, uns_nn, casoIgual_K, ?_, by rwa [hp]⟩
  have h := casoIgual_eta (K := K) hd0 hd1
  rw [hp] at h
  have h2 := he2.trans_le (min_le_right _ _)
  rw [h, mul_comm] at h2
  have := lt_of_mul_lt_mul_right h2 hk.le
  linarith

/-! ## Exemplos concretos -/

/-- No exemplo de `Chance.lean` (larguras 2, 1, 2 e `β = 1`), `p = 4 (1 - η)` exatamente. -/
theorem exemplo_igualdade : exemplo.p pontoEx = 4 * (1 - exemplo.eta pontoEx) := by
  have h := exemplo.p_eq_K pontoEx_nonneg (by rw [exemplo_beta]; exact one_pos) (by
    intro i _
    rw [exemplo_beta, exemplo_larg]
    fin_cases i <;> simp)
  rw [exemplo_K] at h
  norm_num at h ⊢
  exact h

theorem exemplo_p_le : exemplo.p pontoEx ≤ 1 / 2 := by
  have h := exemplo.p_le_div pontoEx_nonneg (by rw [exemplo_beta]; exact one_pos) (i := 0)
    (by rw [exemplo_larg]; simp)
  rw [exemplo_beta, exemplo_larg] at h
  simpa using h

/-- As hipóteses da regra de segurança `p_le_of_eta` valem no exemplo com `ε = 1/2` e `k = 3`,
sem `β = 0`. -/
example : exemplo.K pontoEx ≤ 3 ∧ 1 - (1 / 2) / ((3 : ℕ) + 1) ≤ exemplo.eta pontoEx ∧
    exemplo.eta pontoEx < 1 := by
  have h1 := exemplo_igualdade
  have h2 := exemplo_p_le
  have h3 := exemplo_p_pos
  refine ⟨exemplo_K.le, ?_, by linarith⟩
  push_cast
  linarith

end ChanceJusta

end Hardness
