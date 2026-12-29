/-
# Exemplos concretos, e o contraexemplo de `p ≥ 2 (1 - η)` sem hipótese

Os principais resultados de `Basic`, `Lei` e `CotaInferior` aparecem aqui aplicados a dados
concretos que satisfazem as hipóteses. Nem todos: `etaPond_escala` e `p_ge_min`, por exemplo,
não têm aplicação neste arquivo. No exemplo central, o coeficiente está em `[1, 3]`, `x = 10`,
`b = 20`, com `η = 3/4` e `p = 1/2`.
-/
import Hardness.CotaInferior
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Basic

open MeasureTheory Set

namespace Hardness.Exemplos

/-- Uma variável, coeficiente em `[1, 3]`, lado direito fixo em `b`. -/
def linha (b : ℝ) : Restricao 1 where
  lo _ := 1
  hi _ := 3
  bLo := b
  bHi := b
  lo_le_hi _ := by norm_num
  bLo_le_bHi := le_rfl

/-- O plano `x = 10`. -/
def dez : Fin 1 → ℝ := fun _ => 10

theorem dez_nonneg : ∀ i, 0 ≤ dez i := fun _ => by norm_num [dez]

theorem Z_linha (b : ℝ) (u : Fin 2 → ℝ) : (linha b).Z dez u = 20 * u 1 + (10 - b) := by
  simp [Restricao.Z, Restricao.coef, Restricao.rhs, linha, dez]; ring

theorem supZ_linha (b : ℝ) : (linha b).supZ dez = 30 - b := by
  simp [Restricao.supZ, linha, dez]; norm_num

theorem infZ_linha (b : ℝ) : (linha b).infZ dez = 10 - b := by
  simp [Restricao.infZ, linha, dez]

theorem EZpos_linha (b : ℝ) :
    (linha b).EZpos dez = ∫ t in (0 : ℝ)..1, max (20 * t + (10 - b)) 0 := by
  simp only [Restricao.EZpos, Z_linha]
  rw [integral_coord (k := 2) 1 (f := fun t => max (20 * t + (10 - b)) 0) (by fun_prop),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

theorem integral_reta (a b d : ℝ) :
    ∫ t in a..b, (20 * t + d) = 10 * (b ^ 2 - a ^ 2) + d * (b - a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## O exemplo exato: `b = 20` -/

theorem beta_20 : (linha 20).beta dez = 10 := by
  rw [Restricao.beta, supZ_linha]; norm_num

theorem EZpos_20 : (linha 20).EZpos dez = 5 / 2 := by
  have hc : Continuous fun t : ℝ => max (20 * t + (10 - 20)) 0 := by fun_prop
  rw [EZpos_linha, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_),
    intervalIntegral.integral_congr (a := 1 / 2) (g := fun t => 20 * t + (10 - 20))
      (fun t ht => ?_), integral_reta, intervalIntegral.integral_const]
  · norm_num
  · rw [uIcc_of_le (by norm_num)] at ht
    exact max_eq_left (by linarith [ht.1])
  · rw [uIcc_of_le (by norm_num)] at ht
    exact max_eq_right (by linarith [ht.2])

/-- **Exemplo exato, a nota**: coeficiente em `[1, 3]`, `x = 10`, `b = 20` dá `η = 3/4`. -/
theorem eta_20 : (linha 20).eta dez = 3 / 4 := by
  rw [Restricao.eta, beta_20, EZpos_20]; norm_num

/-- **Exemplo exato, a chance de falha**: nos mesmos dados, `p = 1/2`. -/
theorem p_20 : (linha 20).p dez = 1 / 2 := by
  have h := (measurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc 0 1)) 1)
  have hs : {u : Fin 2 → ℝ | 0 < (linha 20).Z dez u} = Function.eval 1 ⁻¹' Ioi (1 / 2 : ℝ) := by
    ext u
    simp only [Z_linha, mem_ofPred_eq, mem_preimage, Function.eval, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [Restricao.p, hs, cubo, h.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    measureReal_restrict_apply measurableSet_Ioi]
  have : Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [this, Real.volume_real_Ioc_of_le (by norm_num)]
  norm_num

/-- A definição original dá o mesmo valor: `∫₀¹ P(Z ≤ 10 α) dα = 3/4`. -/
example : (linha 20).etaOrig dez = 3 / 4 := by
  rw [(linha 20).etaOrig_eq_eta dez_nonneg, eta_20]

/-- A cota `p ≥ 2 (1 - η)` é atingida aqui, logo a constante 2 não melhora. -/
theorem cota_atingida : (linha 20).p dez = 2 * (1 - (linha 20).eta dez) := by
  rw [eta_20, p_20]; norm_num

example : (linha 20).eta dez ∈ Icc (0 : ℝ) 1 := (linha 20).eta_mem_Icc dez_nonneg
example : 1 - (linha 20).eta dez ≤ (linha 20).p dez := (linha 20).p_ge_one_sub_eta dez_nonneg
example : 2 * (1 - (linha 20).eta dez) ≤ (linha 20).p dez :=
  (linha 20).p_ge_two_mul dez_nonneg (by rw [p_20]; norm_num)
example : 2 * (1 - (linha 20).eta dez) ≤ (linha 20).p dez :=
  (linha 20).p_ge_two_mul_of_eta dez_nonneg (by rw [eta_20]; norm_num)
example : 2 * (1 - (linha 20).eta dez) ≤ (linha 20).p dez :=
  (linha 20).p_ge_two_mul_of_infZ dez_nonneg (by rw [infZ_linha]; norm_num)
example : ((linha 20).escala 3 (by norm_num)).eta dez = 3 / 4 := by
  rw [Restricao.eta_escala, eta_20]
example : ((linha 20).trocaUnidade (fun _ => 1000) (fun _ => by norm_num)).eta
    (fun i => 1000 * dez i) = 3 / 4 := by
  rw [Restricao.eta_trocaUnidade, eta_20]

/-! ## Falha certa: `b = 5` -/

theorem beta_5 : (linha 5).beta dez = 25 := by
  rw [Restricao.beta, supZ_linha]; norm_num

theorem eta_5 : (linha 5).eta dez = 2 / 5 := by
  have hE : (linha 5).EZpos dez = 15 := by
    rw [EZpos_linha, intervalIntegral.integral_congr (g := fun t => 20 * t + (10 - 5))
      (fun t ht => ?_), integral_reta]
    · norm_num
    · rw [uIcc_of_le (by norm_num)] at ht
      exact max_eq_left (by linarith [ht.1])
  rw [Restricao.eta, beta_5, hE]; norm_num

theorem p_5 : (linha 5).p dez = 1 :=
  (linha 5).p_eq_one_of_infZ_pos dez_nonneg (by rw [infZ_linha]; norm_num)

/-- **Sem hipótese, `p ≥ 2 (1 - η)` é falso.** Coeficiente em `[1, 3]`, `x = 10`, `b = 5`: a
restrição falha sempre, `p = 1`, `η = 2/5` e `2 (1 - η) = 6/5`. -/
theorem p_ge_two_mul_falso :
    ¬ ∀ (n : ℕ) (c : Restricao n) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → 2 * (1 - c.eta x) ≤ c.p x := by
  intro h
  have := h 1 (linha 5) dez dez_nonneg
  rw [eta_5, p_5] at this
  norm_num at this

/-- **Somar uma constante a `Z` pode mudar a nota** (Proposição `prop:affine`, parte (iv)): de
`b = 20` para `b = 5`, `Z` sobe 15 em todo cenário e a nota cai de `3/4` para `2/5`. Refuta a
invariância para toda translação; em casos particulares a nota pode não mudar (por exemplo, se `β`
continua 0). -/
theorem translacao_muda_eta : (∀ u, (linha 5).Z dez u = (linha 20).Z dez u + 15) ∧
    (linha 5).eta dez ≠ (linha 20).eta dez := by
  refine ⟨fun u => ?_, ?_⟩
  · rw [Z_linha, Z_linha]; ring
  · rw [eta_5, eta_20]; norm_num

/-! ## Nota 1: `b = 40` -/

theorem beta_40 : (linha 40).beta dez = 0 := by
  rw [Restricao.beta, supZ_linha]; norm_num

/-- Nota 1 com incerteza de verdade: `Z` varia em `[-30, -10]`. -/
theorem eta_40 : (linha 40).eta dez = 1 := ((linha 40).eta_eq_one_iff dez_nonneg).2 beta_40

example : ∀ᵐ u ∂cubo 2, (linha 40).Z dez u ≤ 0 :=
  ((linha 40).eta_eq_one_iff_ae dez_nonneg).1 eta_40
/-- E o outro lado do "se e só se": com `b = 20` a violação não é quase certamente `≤ 0`. -/
example : ¬ ∀ᵐ u ∂cubo 2, (linha 20).Z dez u ≤ 0 := fun h => by
  have := ((linha 20).eta_eq_one_iff_ae dez_nonneg).2 h
  rw [eta_20] at this
  norm_num at this

/-! ## Versão ponderada: pesos `1/3` e `2/3` -/

noncomputable def pesos : Pesos 2 where
  peso := ![1 / 3, 2 / 3]
  pos j := by fin_cases j <;> norm_num
  soma := by rw [Fin.sum_univ_two]; norm_num

/-- `η = (1/3)(3/4) + (2/3)·1 = 11/12`. -/
theorem etaPond_exemplo : etaPond pesos ![linha 20, linha 40] dez = 11 / 12 := by
  simp only [etaPond, Fin.sum_univ_two, pesos, Matrix.cons_val_zero, Matrix.cons_val_one, eta_20,
    eta_40]
  norm_num

example : etaPond pesos ![linha 20, linha 40] dez ∈ Icc (0 : ℝ) 1 :=
  etaPond_mem_Icc _ _ dez_nonneg
/-- Nota ponderada 1 com duas linhas incertas, ambas sempre satisfeitas. -/
example : etaPond pesos ![linha 40, linha 30] dez = 1 := by
  rw [etaPond_eq_one_iff _ _ dez_nonneg, Fin.forall_fin_two]
  refine ⟨beta_40, ?_⟩
  change (linha 30).beta dez = 0
  rw [Restricao.beta, supZ_linha]; norm_num
example : ¬ ∀ j, ∀ d ∈ ((![linha 20, linha 40] : Fin 2 → Restricao 1) j).caixa,
    ∑ i, d.1 i * dez i - d.2 ≤ 0 := fun h => by
  have := (etaPond_eq_one_iff_forall pesos _ dez_nonneg).2 h
  rw [etaPond_exemplo] at this
  norm_num at this

/-! ## Duas variáveis, um coeficiente sem incerteza e lado direito incerto -/

/-- `a_1 ∈ [1, 3]`, `a_2 = 2` (largura zero), `b ∈ [10, 20]`. -/
def mista : Restricao 2 where
  lo := ![1, 2]
  hi := ![3, 2]
  bLo := 10
  bHi := 20
  lo_le_hi i := by fin_cases i <;> norm_num
  bLo_le_bHi := by norm_num

def plano : Fin 2 → ℝ := ![5, 1]

theorem plano_nonneg : ∀ i, 0 ≤ plano i := fun i => by fin_cases i <;> norm_num [plano]

theorem beta_mista : mista.beta plano = 7 := by
  simp [Restricao.beta, Restricao.supZ, mista, plano, Fin.sum_univ_two]; norm_num

/-- O pior caso 7 é atingido em `a = (3, 2)`, `b = 10`, e o melhor é `-13`. -/
example : IsGreatest ((fun d : (Fin 2 → ℝ) × ℝ => ∑ i, d.1 i * plano i - d.2) '' mista.caixa) 7 := by
  have h := mista.isGreatest_supZ_caixa plano_nonneg
  have : mista.supZ plano = 7 := by
    simp [Restricao.supZ, mista, plano, Fin.sum_univ_two]; norm_num
  rwa [this] at h

theorem infZ_mista : mista.infZ plano = -13 := by
  simp [Restricao.infZ, mista, plano, Fin.sum_univ_two]; norm_num

example : 2 * (1 - mista.eta plano) ≤ mista.p plano :=
  mista.p_ge_two_mul_of_infZ plano_nonneg (by rw [infZ_mista]; norm_num)
example : mista.etaOrig plano = 1 - mista.EZpos plano / 7 := by
  rw [← beta_mista]
  exact mista.violacao_media plano_nonneg (by rw [beta_mista]; norm_num)

/-- A lei dos dados de `mista`: `b` uniforme em `[10, 20]`, `a_1` uniforme em `[1, 3]`, `a_2 = 2`.
-/
example : (cubo 3).map (fun u => (Fin.cons (mista.rhs u) (mista.coef u) : Fin 3 → ℝ)) =
    Measure.pi fun k => uniforme ((![10, 1, 2] : Fin 3 → ℝ) k) ((![20, 3, 2] : Fin 3 → ℝ) k) :=
  mista.lei_dados
example : uniforme 2 2 = Measure.dirac 2 := by simp [uniforme]

end Hardness.Exemplos
