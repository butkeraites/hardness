/-
# Nota agregada: exemplos e contraexemplos

Fonte: `docs/Study_of_hardness/main.tex`, eq. `eq:etaagg` e Proposição `prop:affine`. Todos os
exemplos têm uma variável e duas linhas.
-/
import Hardness.Agregada

open MeasureTheory Set

namespace Hardness

namespace Agregada

open ExemploMedia

theorem beta_linha {l h bl bh : ℝ} (h₁ : l ≤ h) (h₂ : bl ≤ bh) (t : ℝ) :
    (linha l h bl bh h₁ h₂).beta ![t] = max (h * t - bl) 0 := by
  simp [linha, Restricao.beta, Restricao.supZ]

theorem EZpos_linha {l h bl bh : ℝ} (h₁ : l ≤ h) (h₂ : bl ≤ bh) {t : ℝ} (ht : 0 ≤ t)
    (hf : 0 ≤ l * t - bh) :
    (linha l h bl bh h₁ h₂).EZpos ![t] = (l + h) / 2 * t - (bl + bh) / 2 := by
  rw [Restricao.EZpos_de_falha_certa _ (by simpa using ht) (by simpa [linha] using hf)]
  simp [linha]

theorem EZpos_linha_zero {l h bl bh : ℝ} (h₁ : l ≤ h) (h₂ : bl ≤ bh) {t : ℝ} (ht : 0 ≤ t)
    (hs : h * t - bl ≤ 0) : (linha l h bl bh h₁ h₂).EZpos ![t] = 0 :=
  (Restricao.EZpos_eq_zero_iff _ (by simpa using ht)).2 (by simpa [linha, Restricao.supZ] using hs)

/-! ## Escalas diferentes por linha -/

/-- `a₁ ∈ [1/2, 1]` e `a₂ ∈ [0, 1]`, as duas com `b = 0`. -/
noncomputable def ds : Fin 2 → Restricao 1 :=
  ![linha (1 / 2) 1 0 0 (by norm_num) le_rfl, linha 0 1 0 0 (by norm_num) le_rfl]

/-- Fatores de escala: 1 na primeira linha, 2 na segunda. -/
noncomputable def fator : Fin 2 → ℝ := ![1, 2]

theorem fator_pos (j : Fin 2) : 0 < fator j := by fin_cases j <;> simp [fator]

theorem etaAgg_ds : etaAgg ds ![1] = 3 / 8 := by
  have h1 : B ds ![1] = 2 := by
    simp only [B, Fin.sum_univ_two, ds, Matrix.cons_val_zero, Matrix.cons_val_one, beta_linha]
    norm_num
  have h2 : E ds ![1] = 5 / 4 := by
    simp only [E, Fin.sum_univ_two, ds, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [EZpos_linha _ _ (by norm_num) (by norm_num), EZpos_linha _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [etaAgg, h1, h2]; norm_num

theorem etaAgg_ds_escala :
    etaAgg (fun j => (ds j).escala (fator j) (fator_pos j)) ![1] = 5 / 12 := by
  have h1 : B (fun j => (ds j).escala (fator j) (fator_pos j)) ![1] = 3 := by
    simp only [B, Restricao.beta_escala, Fin.sum_univ_two, ds, fator, Matrix.cons_val_zero,
      Matrix.cons_val_one, beta_linha]
    norm_num
  have h2 : E (fun j => (ds j).escala (fator j) (fator_pos j)) ![1] = 7 / 4 := by
    simp only [E, Restricao.EZpos_escala, Fin.sum_univ_two, ds, fator, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [EZpos_linha _ _ (by norm_num) (by norm_num), EZpos_linha _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [etaAgg, h1, h2]; norm_num

/-- **2d. Escalas diferentes por linha mudam a nota agregada** (contraste com a ponderada, que é
invariante: `etaPond_escala`). Multiplicar por 2 os dois lados da segunda linha,
que é a mesma restrição, leva a nota de `3/8` a `5/12`. -/
theorem escala_por_linha_falsa :
    ¬ ∀ (m n : ℕ) (cs : Fin m → Restricao n) (r : Fin m → ℝ) (hr : ∀ j, 0 < r j) (x : Fin n → ℝ),
      (∀ i, 0 ≤ x i) → etaAgg (fun j => (cs j).escala (r j) (hr j)) x = etaAgg cs x := by
  intro h
  have := h 2 1 ds fator fator_pos ![1] (by simp)
  rw [etaAgg_ds, etaAgg_ds_escala] at this
  norm_num at this

/-- Exemplo da identidade: com as linhas de `ds` independentes ou com os mesmos sorteios, a
definição por integral dá `3/8`; a mesma escala nas duas linhas não muda esse valor. -/
theorem exemplo_identidade :
    etaAggOrig ds (Measure.pi fun _ : Fin 2 => cubo 2) (fun j ω => ω j) ![1] = 3 / 8 ∧
    etaAggOrig ds (cubo 2) (fun _ ω => ω) ![1] = 3 / 8 ∧
    etaAgg (fun j => (ds j).escala 2 two_pos) ![1] = 3 / 8 := by
  have hx : ∀ i, (0 : ℝ) ≤ (![1] : Fin 1 → ℝ) i := by simp
  exact ⟨(identidade_independente ds hx).trans etaAgg_ds,
    (identidade_mesmos_dados ds hx).trans etaAgg_ds, (etaAgg_escala ds two_pos _).trans etaAgg_ds⟩

/-! ## A convexidade cai com duas linhas -/

/-- `a₁ ∈ [-3,-2]`, `b₁ ∈ [-2,0]`; `a₂ ∈ [0,1]`, `b₂ ∈ [-1,-9/10]`. Larguras todas positivas. -/
noncomputable def vs : Fin 2 → Restricao 1 :=
  ![linha (-3) (-2) (-2) 0 (by norm_num) (by norm_num),
    linha 0 1 (-1) (-9 / 10) (by norm_num) (by norm_num)]

/-- As três notas agregadas: `7/20`, `11/40`, `7/20`. A segunda linha sempre falha; a primeira entra
na folga em `x = 1`, e ali o denominador `B` perde a parcela dela. -/
theorem notas_vs : etaAgg vs ![0] = 7 / 20 ∧ etaAgg vs ![1] = 11 / 40 ∧
    etaAgg vs ![2] = 7 / 20 := by
  have hB : ∀ t : ℝ, B vs ![t] = max (-2 * t - -2) 0 + max (1 * t - -1) 0 := fun t => by
    simp only [B, Fin.sum_univ_two, vs, Matrix.cons_val_zero, Matrix.cons_val_one, beta_linha]
  have hE : ∀ t : ℝ, E vs ![t] = (vs 0).EZpos ![t] + (vs 1).EZpos ![t] := fun t => by
    simp only [E, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · have h2 : E vs ![0] = 39 / 20 := by
      rw [hE]
      simp only [vs, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [EZpos_linha _ _ (by norm_num) (by norm_num), EZpos_linha _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [etaAgg, hB, h2]; norm_num
  · have h2 : E vs ![1] = 29 / 20 := by
      rw [hE]
      simp only [vs, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [EZpos_linha_zero _ _ (by norm_num) (by norm_num),
        EZpos_linha _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [etaAgg, hB, h2]; norm_num
  · have h2 : E vs ![2] = 39 / 20 := by
      rw [hE]
      simp only [vs, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [EZpos_linha_zero _ _ (by norm_num) (by norm_num),
        EZpos_linha _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [etaAgg, hB, h2]; norm_num

/-- **3c. A convexidade é falsa para a nota agregada com duas linhas**, mesmo com todas as larguras
positivas: no nível `7/20`, `x = 0` e `x = 2` entram e `x = 1` não. -/
theorem agregada_nao_convexa :
    (∀ j, (∀ i, (vs j).lo i < (vs j).hi i) ∧ (vs j).bLo < (vs j).bHi) ∧
      ¬ Convex ℝ {x : Fin 1 → ℝ | (∀ i, 0 ≤ x i) ∧ 7 / 20 ≤ etaAgg vs x} := by
  refine ⟨fun j => ?_, nao_convexo_de_vale notas_vs.1.ge notas_vs.2.2.ge
    (by rw [notas_vs.2.1]; norm_num)⟩
  fin_cases j <;> norm_num [vs, linha]

/-- Exemplo de `convexa_expostas`: em `x = 0` as duas linhas de `vs` têm pior caso positivo, e em
`x = 2` a primeira não tem. É a saída da primeira linha que quebra a convexidade. -/
theorem expostas_vs : (∀ j, 0 < (vs j).supZ ![0]) ∧ (vs 0).supZ ![2] < 0 := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [vs, linha, Restricao.supZ]
  · norm_num [vs, linha, Restricao.supZ]

/-! ## Não há teto que só dependa do número de linhas e de termos -/

/-- Uma linha pequena que sempre falha, `a ∈ [ε²/2, ε²]` e `b = 0`, ao lado de uma linha maior que
quase nunca falha, `a ∈ [0,1]` e `b = 1 - ε`. -/
noncomputable def esconde (ε : ℝ) : Fin 2 → Restricao 1 :=
  ![linha (ε ^ 2 / 2) (ε ^ 2) 0 0 (by nlinarith [sq_nonneg ε]) le_rfl,
    linha 0 1 (1 - ε) (1 - ε) zero_le_one le_rfl]

theorem etaAgg_esconde {ε : ℝ} (h0 : 0 < ε) : 1 - 2 * ε ≤ etaAgg (esconde ε) ![1] := by
  have hx : ∀ i, (0 : ℝ) ≤ (![1] : Fin 1 → ℝ) i := by simp
  have hb2 : (linha 0 1 (1 - ε) (1 - ε) zero_le_one le_rfl).beta ![1] = ε := by
    rw [beta_linha, max_eq_left (by linarith)]; ring
  have hB : B (esconde ε) ![1] = ε ^ 2 + ε := by
    simp only [B, Fin.sum_univ_two, esconde, Matrix.cons_val_zero, Matrix.cons_val_one, hb2]
    rw [beta_linha, max_eq_left (by nlinarith [sq_nonneg ε])]; ring
  have hE1 : (linha (ε ^ 2 / 2) (ε ^ 2) 0 0 (by nlinarith [sq_nonneg ε]) le_rfl).EZpos ![1]
      ≤ ε ^ 2 := by
    refine (Restricao.EZpos_le_beta _ hx).trans (le_of_eq ?_)
    rw [beta_linha, max_eq_left (by nlinarith [sq_nonneg ε])]; ring
  have hE2 : (linha 0 1 (1 - ε) (1 - ε) zero_le_one le_rfl).EZpos ![1] ≤ ε ^ 2 := by
    have hl : (linha 0 1 (1 - ε) (1 - ε) zero_le_one le_rfl).larg ![1] (Fin.succ 0) = 1 := by
      simp [Restricao.larg, linha]
    have h2 := Restricao.p_le_div _ hx (by rw [hb2]; exact h0) (i := Fin.succ 0)
      (by rw [hl]; exact one_pos)
    rw [hl, hb2, div_one] at h2
    have h3 := Restricao.EZpos_le_beta_mul_p (linha 0 1 (1 - ε) (1 - ε) zero_le_one le_rfl) hx
    rw [hb2] at h3
    nlinarith
  have hE : E (esconde ε) ![1] ≤ 2 * ε ^ 2 := by
    simp only [E, Fin.sum_univ_two, esconde, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  rw [le_etaAgg_iff _ hx (by linarith), hB]
  nlinarith [pow_pos h0 3]

/-- **4c. Nota agregada tão alta quanto se queira, com falha certa.** Para todo `τ < 1` há duas
linhas de uma variável em que `η_agg ≥ τ` e, qualquer que seja a dependência entre elas, alguma
linha falha com probabilidade 1. A linha que falha tem `β` pequeno e some na soma. -/
theorem nota_alta_falha_certa {τ : ℝ} (hτ : τ < 1) : ∃ cs : Fin 2 → Restricao 1,
    τ ≤ etaAgg cs ![1] ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U : Fin 2 → Ω → Fin 2 → ℝ), (∀ j, MeasurePreserving (U j) μ (cubo 2)) →
      μ.real {ω | ∃ j, 0 < (cs j).Z ![1] (U j ω)} = 1 := by
  set ε := min 1 ((1 - τ) / 2)
  have h0 : 0 < ε := lt_min one_pos (by linarith)
  have h2 : ε ≤ (1 - τ) / 2 := min_le_right _ _
  refine ⟨esconde ε, le_trans (by linarith) (etaAgg_esconde h0), fun μ _ U hU => ?_⟩
  have h3 : ∀ᵐ u ∂cubo 2, 0 < (esconde ε 0).Z ![1] u := by
    filter_upwards [ae_mem_cubo] with u hu
    have h4 := (hu 1).1
    simp only [esconde, Matrix.cons_val_zero, linha, Restricao.Z, Restricao.coef, Restricao.rhs]
    simp
    nlinarith [pow_pos h0 2, mul_nonneg (pow_pos h0 2).le h4]
  have h5 : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ j, 0 < (esconde ε j).Z ![1] (U j ω)} :=
    ((hU 0).quasiMeasurePreserving.ae h3).mono fun ω hω => ⟨0, hω⟩
  exact (measureReal_congr (Filter.eventuallyEqSet_univ.2 h5)).trans probReal_univ

/-- **4d. Nenhuma constante `C` dá `P(alguma linha falha) ≤ C (1 - η_agg)`**, nem com duas linhas
independentes, uma variável e no máximo um termo aleatório por linha. Por isso `teto_agregada` traz
o fator `L B`. -/
theorem teto_agregada_falso (C : ℝ) : ∃ cs : Fin 2 → Restricao 1,
    C * (1 - etaAgg cs ![1]) <
      (Measure.pi fun _ : Fin 2 => cubo 2).real {ω | ∃ j, 0 < (cs j).Z ![1] (ω j)} := by
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨cs, h1, h2⟩ := nota_alta_falha_certa (τ := 1 - 1 / (|C| + 1))
    (by have := one_div_pos.2 hC; linarith)
  refine ⟨cs, ?_⟩
  have h5 := h2 (Measure.pi fun _ : Fin 2 => cubo 2) (fun j ω => ω j)
    fun j => measurePreserving_eval (fun _ : Fin 2 => cubo 2) j
  refine lt_of_lt_of_eq ?_ h5.symm
  have h3 : 0 ≤ 1 - etaAgg cs ![1] := sub_nonneg.2 (etaAgg_mem_Icc cs (by simp)).2
  have h4 : 1 - etaAgg cs ![1] ≤ 1 / (|C| + 1) := by linarith
  calc C * (1 - etaAgg cs ![1]) ≤ |C| * (1 - etaAgg cs ![1]) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h3
    _ ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg C)
    _ < 1 := by rw [mul_one_div, div_lt_one hC]; linarith

end Agregada

end Hardness
