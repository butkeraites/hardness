/-
# Nota Hardness e chance de falha

`p = P(Z > 0)` é a chance de a restrição falhar; `eta` é a nota; `K x` é o número de termos
incertos que de fato pesam em `x`. Hipótese comum: `x ≥ 0`, como no artigo. A nota
não é uma probabilidade; as desigualdades daqui dizem quanto uma limita a outra.
-/
import Hardness.Lei
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set

namespace Hardness

namespace Restricao

variable {n : ℕ} (c : Restricao n) {x : Fin n → ℝ}

/-- Termos incertos que pesam em `x`: os de largura positiva. -/
noncomputable def ativos (x : Fin n → ℝ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => 0 < c.larg x i

/-- `K(x)`: número de termos incertos com largura positiva. -/
noncomputable def K (x : Fin n → ℝ) : ℕ := (c.ativos x).card

theorem mem_ativos {i : Fin (n + 1)} : i ∈ c.ativos x ↔ 0 < c.larg x i := by simp [ativos]

/-- O lado direito conta em `K` se e só se é incerto. -/
theorem zero_mem_ativos : 0 ∈ c.ativos x ↔ c.bLo < c.bHi := by simp [mem_ativos, larg]

/-- O coeficiente `i` conta em `K` se e só se é incerto e `x_i > 0`. -/
theorem succ_mem_ativos (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    i.succ ∈ c.ativos x ↔ c.lo i < c.hi i ∧ 0 < x i := by
  rw [mem_ativos, larg, Fin.cons_succ]
  constructor
  · intro h
    have h1 := (pos_iff_pos_of_mul_pos h)
    have h2 : 0 < x i := lt_of_le_of_ne (hx i) fun h0 => by simp [← h0] at h
    exact ⟨sub_pos.1 (h1.2 h2), h2⟩
  · rintro ⟨h1, h2⟩
    exact mul_pos (sub_pos.2 h1) h2

theorem K_le (x : Fin n → ℝ) : c.K x ≤ n + 1 := by
  simpa [K] using Finset.card_le_univ (c.ativos x)

/-- Fator de encolhimento: `t` nos termos ativos, `1` nos parados. -/
noncomputable def fator (x : Fin n → ℝ) (t : ℝ) (i : Fin (n + 1)) : ℝ :=
  if i ∈ c.ativos x then t else 1

/-- Encolhe o cubo em direção ao canto adverso, só nos termos ativos. -/
noncomputable def encolhe (x : Fin n → ℝ) (t : ℝ) (u : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => canto n i + c.fator x t i * (u i - canto n i)

theorem reflete_encolhe (t : ℝ) (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflete (c.encolhe x t u) i = c.fator x t i * reflete u i := by
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [reflete, encolhe, canto]
  ring

/-- Ao encolher por `t`, a distância de `Z` ao pior caso é multiplicada por `t`. -/
theorem Z_encolhe (hx : ∀ i, 0 ≤ x i) (t : ℝ) (u : Fin (n + 1) → ℝ) :
    c.Z x (c.encolhe x t u) = c.supZ x - t * (c.supZ x - c.Z x u) := by
  rw [Z_eq, Z_eq, sub_sub_cancel, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflete_encolhe, fator]
  split_ifs with h
  · ring
  · have : c.larg x i = 0 :=
      le_antisymm (not_lt.1 fun h' => h (c.mem_ativos.2 h')) (c.larg_nonneg hx i)
    simp [this]

theorem encolhe_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : Fin (n + 1) → ℝ}
    (hu : u ∈ Icc (0 : Fin (n + 1) → ℝ) 1) : c.encolhe x t u ∈ Icc (0 : Fin (n + 1) → ℝ) 1 := by
  have key : ∀ i, c.encolhe x t u i ∈ Icc (0 : ℝ) 1 := by
    intro i
    have h1 := canto_mem (n := n) i
    have h2 : u i ∈ Icc (0 : ℝ) 1 := ⟨hu.1 i, hu.2 i⟩
    have h3 : c.fator x t i ∈ Icc (0 : ℝ) 1 := by
      unfold fator; split_ifs
      · exact ht
      · simp
    have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem h1 h2 h3
    simpa [encolhe] using this
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

/-- O encolhimento multiplica o volume por `t ^ K`. -/
theorem volume_encolhe {t : ℝ} (ht : 0 ≤ t) (s : Set (Fin (n + 1) → ℝ)) :
    volume (c.encolhe x t '' s) = ENNReal.ofReal (t ^ c.K x) * volume s := by
  have h1 : c.encolhe x t '' s
      = (fun v => (canto n - Matrix.toLin' (Matrix.diagonal (c.fator x t)) (canto n)) + v) ''
        (Matrix.toLin' (Matrix.diagonal (c.fator x t)) '' s) := by
    rw [image_image]
    refine image_congr fun u _ => ?_
    funext i
    simp [encolhe, Matrix.mulVec_diagonal]
    ring
  have h2 : ∏ i, c.fator x t i = t ^ c.K x := by
    simp [fator, K]
  rw [h1, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_diagonal, h2, abs_of_nonneg (pow_nonneg ht _)]

/-- Os pontos do cubo em que `Z > s`. -/
theorem cubo_Z (x : Fin n → ℝ) (s : ℝ) :
    cubo (n + 1) {u | s < c.Z x u} = volume ({u | s < c.Z x u} ∩ Icc 0 1) := by
  rw [cubo_eq_restrict, Measure.restrict_apply
    (measurableSet_lt measurable_const (c.continuous_Z x).measurable)]

theorem beta_eq_supZ (hb : 0 < c.beta x) : c.beta x = c.supZ x :=
  max_eq_left (by by_contra h; exact hb.ne' (max_eq_right (not_le.1 h).le))

/-- Se `β = 0`, a restrição não falha. -/
theorem p_eq_zero (hx : ∀ i, 0 ≤ x i) (h0 : c.beta x = 0) : c.p x = 0 := by
  have := (c.beta_eq_zero_iff_ae hx).1 h0
  rw [ae_iff] at this
  simp only [not_le] at this
  simp [p, measureReal_def, this]

theorem beta_eq_zero_of_not (h : ¬ 0 < c.beta x) : c.beta x = 0 :=
  le_antisymm (not_lt.1 h) (c.beta_nonneg x)

/-- Passo central: `t^K · P(Z > 0) ≤ P(Z > (1-t) β)`. -/
theorem pow_mul_p_le (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) {t : ℝ} (h0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ c.K x * c.p x ≤ (cubo (n + 1)).real {u | (1 - t) * c.beta x < c.Z x u} := by
  have hs := c.beta_eq_supZ hb
  have hsub : c.encolhe x t '' ({u | 0 < c.Z x u} ∩ Icc 0 1)
      ⊆ {u | (1 - t) * c.beta x < c.Z x u} ∩ Icc 0 1 := by
    rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, c.encolhe_mem ⟨h0.le, ht1⟩ h2⟩
    have h1' : 0 < c.Z x u := h1
    rw [mem_ofPred_eq, c.Z_encolhe hx, hs]
    nlinarith [mul_pos h0 h1']
  have h := measure_mono (μ := volume) hsub
  rw [c.volume_encolhe h0.le, ← cubo_Z, ← cubo_Z] at h
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h0.le _)] at h'

theorem intervalIntegrable_cauda (x : Fin n → ℝ) :
    IntervalIntegrable (fun α => (cubo (n + 1)).real {u | α * c.beta x < c.Z x u}) volume 0 1 := by
  refine Antitone.intervalIntegrable fun s t hst => measureReal_mono fun u hu => ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hst (c.beta_nonneg x)) hu

theorem integral_pow_mul (k : ℕ) (r : ℝ) :
    ∫ α in (0 : ℝ)..1, (1 - α) ^ k * r = r / (k + 1) := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun t => t ^ k) 1]
  simp [integral_pow]
  ring

/-- **A chance de falha é no máximo `(K+1)(1-η)`.**

`p = P(Z > 0)`, `η` é a nota da restrição (na forma do Lema `lem:mvi`)
e `K` é o número de termos com largura positiva: coeficientes incertos com `x_i > 0`, mais o lado
direito se for incerto. Única hipótese: `x ≥ 0`. Inclui `β = 0` (dá `0 ≤ 0`) e `K = 0`. -/
theorem p_le_K (hx : ∀ i, 0 ≤ x i) : c.p x ≤ (c.K x + 1) * (1 - c.eta x) := by
  by_cases hb : 0 < c.beta x
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1) (c.intervalIntegrable_cauda x)
      (f := fun α => (1 - α) ^ c.K x * c.p x) fun α hα => by
        have := c.pow_mul_p_le hx hb (t := 1 - α) (by linarith [hα.2]) (by linarith [hα.1])
        simpa using this
    rw [integral_pow_mul, c.integral_cauda hx hb, div_le_iff₀ (by positivity)] at h
    rw [eta, ite_eq_left hb]
    linarith
  · have h0 := c.beta_eq_zero_of_not hb
    simp [eta, h0, c.p_eq_zero hx h0]

/-- Versão grosseira de `p_le_K`, contando todos os `n + 1` termos: `p ≤ (n+2)(1-η)`. -/
theorem p_le_total (hx : ∀ i, 0 ≤ x i) : c.p x ≤ (n + 2) * (1 - c.eta x) := by
  refine (c.p_le_K hx).trans
    (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (c.eta_mem_Icc hx).2))
  have : (c.K x : ℝ) ≤ n + 1 := by exact_mod_cast c.K_le x
  linarith

/-- **Regra de segurança: se `η ≥ 1 - ε/(k+1)`, a chance de falha é no máximo `ε`.**

`k` é qualquer número fixo com `K(x) ≤ k`: a regra com limiar constante não precisa conhecer o
`K` de cada ponto. Com `k = K(x)` sai a versão exata. Sem hipótese sobre `ε`. -/
theorem p_le_of_eta (hx : ∀ i, 0 ≤ x i) {k : ℕ} (hk : c.K x ≤ k) {ε : ℝ}
    (h : 1 - ε / (k + 1) ≤ c.eta x) : c.p x ≤ ε := by
  have hk' : (c.K x : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := (c.eta_mem_Icc hx).2
  calc c.p x ≤ (c.K x + 1) * (1 - c.eta x) := c.p_le_K hx
    _ ≤ (k + 1) * (1 - c.eta x) := by
        apply mul_le_mul_of_nonneg_right <;> linarith
    _ ≤ (k + 1) * (ε / (k + 1)) := by
        apply mul_le_mul_of_nonneg_left <;> [linarith; positivity]
    _ = ε := by field_simp

/-- **Tamanho do estouro (Markov): `P(Z > αβ) ≤ (1-η)/α` para todo `α > 0`.**

`αβ` é a fração `α` do pior caso. Vale também com `β = 0`. -/
theorem estouro_markov (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 < α) :
    (cubo (n + 1)).real {u | α * c.beta x < c.Z x u} ≤ (1 - c.eta x) / α := by
  by_cases hb : 0 < c.beta x
  · have h := mul_meas_ge_le_integral_of_nonneg (μ := cubo (n + 1))
      (Filter.Eventually.of_forall fun u => le_max_right (c.Z x u) 0)
      (c.integravel_Zpos x) (α * c.beta x)
    have h2 : (cubo (n + 1)).real {u | α * c.beta x < c.Z x u}
        ≤ (cubo (n + 1)).real {u | α * c.beta x ≤ max (c.Z x u) 0} :=
      measureReal_mono fun u hu => by
        rw [mem_ofPred_eq] at hu ⊢
        exact hu.le.trans (le_max_left _ _)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hα hb).le
    have h4 := h3.trans h
    rw [eta, ite_eq_left hb, sub_sub_cancel, div_div, le_div_iff₀ (mul_pos hb hα)]
    calc _ = _ := by ring
      _ ≤ _ := h4
  · have h0 := c.beta_eq_zero_of_not hb
    have := c.p_eq_zero hx h0
    rw [p] at this
    simp [eta, h0, this]

end Restricao

/-! ## Várias restrições: cota da união -/

section Uniao

variable {m n : ℕ} (cs : Fin m → Restricao n) {x : Fin n → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Fin m → Ω → Fin (n + 1) → ℝ}

/-- **Várias restrições: a chance de alguma falhar é no máximo `Σ_j (K_j+1)(1-η_j)`.** Cada
restrição `j` lê seus dados de `U j`, que tem a lei do cubo; entre restrições a dependência é livre
(dados independentes, iguais ou qualquer acoplamento). Para `m > 0`, `hU` já obriga `μ` a ser
probabilidade; para `m = 0`, `μ` é qualquer medida e a união é vazia. -/
theorem falha_conjunta_le (hx : ∀ i, 0 ≤ x i) (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) :
    μ.real {ω | ∃ j, 0 < (cs j).Z x (U j ω)}
      ≤ ∑ j, ((cs j).K x + 1) * (1 - (cs j).eta x) := by
  rw [ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (le_of_eq ?_) ((cs j).p_le_K hx)
  exact (hU j).measureReal_preimage (s := {u | 0 < (cs j).Z x u})
    (measurableSet_lt measurable_const ((cs j).continuous_Z x).measurable).nullMeasurableSet

/-- **Regra de segurança conjunta**: reparta `ε` em `Σ ε_j ≤ ε` e exija
`η_j ≥ 1 - ε_j/(k_j+1)` com `K_j(x) ≤ k_j`; a chance de alguma restrição falhar fica `≤ ε`.
Sobre `μ` vale o mesmo que em `falha_conjunta_le`. -/
theorem falha_conjunta_le_of_eta (hx : ∀ i, 0 ≤ x i)
    (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) {k : Fin m → ℕ}
    (hk : ∀ j, (cs j).K x ≤ k j) {e : Fin m → ℝ} {ε : ℝ} (he : ∑ j, e j ≤ ε)
    (h : ∀ j, 1 - e j / (k j + 1) ≤ (cs j).eta x) :
    μ.real {ω | ∃ j, 0 < (cs j).Z x (U j ω)} ≤ ε := by
  rw [ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) he)
  refine le_trans (le_of_eq ?_) ((cs j).p_le_of_eta hx (hk j) (h j))
  exact (hU j).measureReal_preimage (s := {u | 0 < (cs j).Z x u})
    (measurableSet_lt measurable_const ((cs j).continuous_Z x).measurable).nullMeasurableSet

/-- **Com a nota ponderada**: se `K_j + 1 ≤ L · peso_j` para todo `j`,
a chance de alguma restrição falhar é no máximo `L (1 - η)`. Com `m` pesos iguais e `K_j ≤ k`,
`L = m (k+1)`. -/
theorem falha_conjunta_le_etaPond (hx : ∀ i, 0 ≤ x i)
    (hU : ∀ j, MeasurePreserving (U j) μ (cubo (n + 1))) (w : Pesos m) {L : ℝ}
    (hL : ∀ j, ((cs j).K x : ℝ) + 1 ≤ L * w.peso j) :
    μ.real {ω | ∃ j, 0 < (cs j).Z x (U j ω)} ≤ L * (1 - etaPond w cs x) := by
  have h1 : L * (1 - etaPond w cs x) = ∑ j, L * w.peso j * (1 - (cs j).eta x) := by
    have : 1 - etaPond w cs x = ∑ j, w.peso j * (1 - (cs j).eta x) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, w.soma, etaPond]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  exact (falha_conjunta_le cs hx hU).trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hL j) (sub_nonneg.2 ((cs j).eta_mem_Icc hx).2))

end Uniao

/-! ## Exemplo concreto

`a₁ x₁ + a₂ x₂ ≤ b` com `a₁ ∈ [1,2]`, `a₂ ∈ [1,3]`, `b ∈ [4,6]`, no ponto `x = (1,1)`. Os três
termos são incertos, o pior caso é `β = 1` e a restrição falha com chance positiva e menor que 1. -/

namespace ExemploChance

/-- A restrição do exemplo. -/
def exemplo : Restricao 2 where
  lo := ![1, 1]
  hi := ![2, 3]
  bLo := 4
  bHi := 6
  lo_le_hi i := by fin_cases i <;> norm_num
  bLo_le_bHi := by norm_num

/-- O ponto do exemplo. -/
def pontoEx : Fin 2 → ℝ := fun _ => 1

theorem pontoEx_nonneg (i : Fin 2) : 0 ≤ pontoEx i := by simp [pontoEx]

theorem exemplo_beta : exemplo.beta pontoEx = 1 := by
  simp [Restricao.beta, Restricao.supZ, exemplo, pontoEx, Fin.sum_univ_two]; norm_num

theorem exemplo_larg : exemplo.larg pontoEx = ![2, 1, 2] := by
  funext i
  fin_cases i
  · change (6 : ℝ) - 4 = 2; norm_num
  · change ((2 : ℝ) - 1) * 1 = 1; norm_num
  · change ((3 : ℝ) - 1) * 1 = 2; norm_num

theorem exemplo_K : exemplo.K pontoEx = 3 := by
  have : exemplo.ativos pontoEx = Finset.univ := by
    ext i
    rw [Restricao.mem_ativos, exemplo_larg]
    fin_cases i <;> simp
  simp [Restricao.K, this]

theorem exemplo_p_pos : 0 < exemplo.p pontoEx := by
  have h := cubo_pos (exemplo.continuous_Z pontoEx) Restricao.canto_mem (by
    rw [Restricao.Z_canto, ← exemplo.beta_eq_supZ (by rw [exemplo_beta]; norm_num), exemplo_beta]
    norm_num)
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

/-- Exemplo da cota: `p > 0`, `β = 1`, `K = 3` e `p ≤ 4 (1 - η)`. -/
example : 0 < exemplo.p pontoEx ∧ exemplo.p pontoEx ≤ 4 * (1 - exemplo.eta pontoEx) := by
  refine ⟨exemplo_p_pos, ?_⟩
  have h := exemplo.p_le_K pontoEx_nonneg
  rw [exemplo_K] at h
  norm_num at h ⊢
  exact h

end ExemploChance

end Hardness
