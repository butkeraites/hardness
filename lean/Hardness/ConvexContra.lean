/-
# Quatro contraexemplos: o que pode falhar sem as hipóteses dos teoremas

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Teoremas `thm:opt-rc`,
`thm:opt-kkt` e `thm:opt-price`, e as Observações `rem:opt-regular` e `rem:opt-duals`. Todos os
exemplos são exatos e têm uma variável:

* a curva de preço `c*(τ)` pode saltar, mesmo com `X` compacto: `custo_nao_continuo`;
* se a incerteza de verdade é pedida só nas restrições ativas, e não nas que têm `sup Z_j(x*) = 0`,
  pode não haver multiplicadores: `kkt_falso`;
* com a mesma hipótese fraca, nem ótimo e multiplicadores únicos dão `∂c*/∂τ_j = λ_j sup Z_j`:
  `preco_falso`;
* estreitar um intervalo pode baixar a nota: `estreitar_piora`.
-/
import Hardness.ConvexKKTDefs
import Hardness.ConvexMedia

open MeasureTheory Set Filter Topology

namespace Hardness

namespace ContraRC

open ExemploMedia ExemploRC

/-- `X = [0, 2]` como poliedro: `x ≤ 2` e `-x ≤ 0`. -/
def A : Fin 2 → Fin 1 → ℝ := ![fun _ => 1, fun _ => -1]
def d : Fin 2 → ℝ := ![2, 0]

theorem mem_X (x : Fin 1 → ℝ) : x ∈ poliedro A d ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 := by
  simp [poliedro, A, d, Fin.forall_fin_two, and_comm]

/-! ## As duas restrições usadas -/

/-- `Z = x - 1`, sem incerteza. -/
def certa : Restricao 1 := linha 1 1 1 1 le_rfl le_rfl

/-- `Z = x - U`, com `U` uniforme em `[0, 2]`. -/
def incerta : Restricao 1 := linha 1 1 0 2 le_rfl (by norm_num)

theorem eta_certa_um {t : ℝ} (ht : t ≤ 1) : certa.eta ![t] = 1 :=
  eta_linha_um _ _ (by linarith)

theorem eta_certa_zero {t : ℝ} (ht : 1 < t) : certa.eta ![t] = 0 := by
  have h : t - 1 ≠ 0 := by linarith
  rw [certa, eta_linha _ _ (by linarith) (by linarith) (by linarith)]
  norm_num
  rw [div_self h, sub_self]

theorem certa_iff {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : s ≤ certa.eta ![t] ↔ t ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    rw [eta_certa_zero (not_le.1 hc)] at h
    linarith
  · intro h
    rwa [eta_certa_um h]

theorem Z_incerta (t : ℝ) (u : Fin 2 → ℝ) : incerta.Z ![t] u = t - 2 * u 0 := by
  simp [incerta, linha, Restricao.Z, Restricao.coef, Restricao.rhs]

theorem supZ_incerta (t : ℝ) : incerta.supZ ![t] = t := by
  simp [incerta, linha, Restricao.supZ]

/-- `E[(x - U)⁺] = x²/4` em `[0, 2]`. -/
theorem EZpos_incerta {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : incerta.EZpos ![t] = t ^ 2 / 4 := by
  have hc : Continuous fun s : ℝ => max (t - 2 * s) 0 := by fun_prop
  have h1 : incerta.EZpos ![t] = ∫ s in (0 : ℝ)..1, max (t - 2 * s) 0 := by
    simp only [Restricao.EZpos, Z_incerta]
    rw [integral_coord (k := 2) 0 (f := fun s => max (t - 2 * s) 0) (by fun_prop),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := t / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun s => t - 2 * s) (fun s hs => ?_),
    intervalIntegral.integral_congr (a := t / 2) (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
    intervalIntegral.integral_const,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · simp only [smul_eq_mul]; ring
  · rw [uIcc_of_le (by linarith)] at hs
    exact max_eq_right (by linarith [hs.1])
  · rw [uIcc_of_le (by linarith)] at hs
    exact max_eq_left (by linarith [hs.2])

theorem eta_incerta {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : incerta.eta ![t] = 1 - t / 4 := by
  rw [Restricao.eta, EZpos_incerta h0 h2, Restricao.beta, supZ_incerta, max_eq_left h0]
  split_ifs with h
  · field_simp
  · have : t = 0 := le_antisymm (not_lt.1 h) h0
    simp [this]

/-- `E[a 1{Z > 0}] = P(U < 1) = 1/2` em `x = 1`. -/
theorem exposicao_incerta : incerta.exposicao ![1] 0 = 1 / 2 := by
  have h := (measurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc 0 1)) 0)
  have hs : {u : Fin 2 → ℝ | 0 < incerta.Z ![1] u} = Function.eval 0 ⁻¹' Iio (1 / 2 : ℝ) := by
    ext u
    simp only [Z_incerta, mem_ofPred_eq, mem_preimage, Function.eval, mem_Iio]
    constructor <;> intro h <;> linarith
  have hc : ∀ u, incerta.coef u 0 = 1 := fun u => by simp [incerta, linha, Restricao.coef]
  have hI : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  simp only [Restricao.exposicao, hc]
  rw [setIntegral_const, smul_eq_mul, mul_one, hs, cubo,
    h.measureReal_preimage measurableSet_Iio.nullMeasurableSet,
    measureReal_restrict_apply measurableSet_Iio, hI, Real.volume_real_Ico_of_le (by norm_num)]
  norm_num

/-! ## A curva de preço pode saltar -/

theorem mem_viavel {m : ℕ} (cs : Fin m → Restricao 1) (τ : Fin m → ℝ) (t : ℝ) :
    ![t] ∈ viavelRC cs (poliedro A d) τ ↔ (0 ≤ t ∧ t ≤ 2) ∧ ∀ j, τ j ≤ (cs j).eta ![t] := by
  simp only [viavelRC, superNivelTodas, mem_inter_iff, mem_X, mem_ofPred_eq, Fin.forall_fin_one,
    Matrix.cons_val_zero]
  tauto

/-- Maximizar `x` em `[0,2]` com `Z = x - 1` certa: custo `-2` na meta `0`. -/
theorem custo_certa_zero : custoRC (fun _ : Fin 1 => certa) (poliedro A d) ![-1] (fun _ => 0)
    = ((-2 : ℝ) : EReal) := by
  refine custo_eq ?_ fun t ht => ((mem_viavel _ _ _).1 ht).1.2
  rw [mem_viavel]
  exact ⟨by norm_num, fun _ => (certa.eta_mem_Icc (by simp)).1⟩

/-- E custo `-1` em toda meta positiva. -/
theorem custo_certa_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    custoRC (fun _ : Fin 1 => certa) (poliedro A d) ![-1] (fun _ => s) = ((-1 : ℝ) : EReal) := by
  refine custo_eq ?_ fun t ht => (certa_iff hs hs1).1 (((mem_viavel _ _ _).1 ht).2 0)
  rw [mem_viavel]
  exact ⟨by norm_num, fun _ => (certa_iff hs hs1).2 le_rfl⟩

/-- **A curva de preço não é contínua em geral.** Aqui `X = [0,2]` é compacto e o custo salta de
`-2` para `-1` logo depois da meta `0`. O que vale é `custoRC_monotone` (não decresce) e
`custoRC_tendsto` (contínua na meta 1). -/
theorem custo_nao_continuo :
    ¬ ContinuousWithinAt
      (fun s : ℝ => custoRC (fun _ : Fin 1 => certa) (poliedro A d) ![-1] fun _ => s) (Icc 0 1) 0 := by
  intro h
  have h1 : Tendsto (fun s : ℝ => custoRC (fun _ : Fin 1 => certa) (poliedro A d) ![-1] fun _ => s)
      (𝓝[Ioc 0 1] 0) (𝓝 ((-2 : ℝ) : EReal)) := by
    rw [← custo_certa_zero]
    exact h.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have h2 : Tendsto (fun s : ℝ => custoRC (fun _ : Fin 1 => certa) (poliedro A d) ![-1] fun _ => s)
      (𝓝[Ioc 0 1] 0) (𝓝 ((-1 : ℝ) : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (custo_certa_pos hs.1 hs.2).symm
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
  have := EReal.coe_injective (tendsto_nhds_unique h1 h2)
  norm_num at this

/-! ## KKT pode falhar se a incerteza só é pedida nas restrições ativas -/

/-- Em `x* = 1`, com meta `1/2`, valem todas as hipóteses de `OtimoRegular`. A restrição tem
`η = 1 ≠ 1/2`, logo não conta como ativa, embora seja ela que segura o ótimo. -/
theorem regular_certa : OtimoRegular (fun _ : Fin 1 => certa) A d ![-1] (fun _ => 1 / 2) ![1] where
  ortante y hy i := by rw [Subsingleton.elim i 0]; exact ((mem_X y).1 hy).1
  meta_mem _ := by norm_num
  otimo := by
    refine ⟨?_, fun y hy => ?_⟩
    · rw [mem_viavel, eta_certa_um le_rfl]; norm_num
    · rw [um_var y, mem_viavel] at hy
      have := (certa_iff (by norm_num) (by norm_num)).1 (hy.2 0)
      simpa using this
  estrito := ⟨![1 / 2], by rw [mem_X]; norm_num, fun _ => Or.inl (by
    simp [certa, linha, Restricao.supZ]; norm_num)⟩
  genuina _ h := by rw [eta_certa_um le_rfl] at h; norm_num at h

/-- Nesse ótimo não há multiplicadores: a equação de estacionariedade vira `-1 = 0`. -/
theorem sem_multiplicadores (lam : Fin 1 → ℝ) (mu : Fin 2 → ℝ) :
    ¬ Multiplicadores (fun _ : Fin 1 => certa) A d ![-1] (fun _ => 1 / 2) ![1] lam mu := by
  intro h
  have hl : lam 0 = 0 := by
    by_contra hc
    have := h.lam_ativa 0 hc
    rw [eta_certa_um le_rfl] at this
    norm_num at this
  have h0 : mu 0 = 0 := by
    by_contra hc
    have := h.mu_ativa 0 hc
    norm_num [A, d] at this
  have h1 : mu 1 = 0 := by
    by_contra hc
    have := h.mu_ativa 1 hc
    norm_num [A, d] at this
  have := h.estacionaria 0
  simp [Fin.sum_univ_two, hl, h0, h1] at this

/-- **Sem incerteza de verdade nas restrições com `sup Z_j(x*) = 0`, KKT pode falhar**: um ótimo que
cumpre `OtimoRegular` pode não ter multiplicadores. Com ela, vale `kkt` (`ConvexKKT.lean`). -/
theorem kkt_falso :
    ¬ ∀ (k m n : ℕ) (cs : Fin m → Restricao n) (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
      (v : Fin n → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ), OtimoRegular cs A d v τ x →
        ∃ lam mu, Multiplicadores cs A d v τ x lam mu := by
  intro h
  obtain ⟨lam, mu, hm⟩ := h 2 1 1 _ _ _ _ _ _ regular_certa
  exact sem_multiplicadores lam mu hm

/-! ## A derivada do preço pode falhar mesmo com unicidade -/

/-- As duas restrições juntas. -/
def par : Fin 2 → Restricao 1 := ![certa, incerta]

theorem mem_par {s t : ℝ} :
    ![t] ∈ viavelRC par (poliedro A d) ![1 / 2, s] ↔ 0 ≤ t ∧ t ≤ 1 ∧ t ≤ 4 * (1 - s) := by
  rw [mem_viavel, Fin.forall_fin_two]
  simp only [par, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [certa_iff (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨⟨h0, h2⟩, h1, hs⟩
    rw [eta_incerta h0 h2] at hs
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, hs⟩
    refine ⟨⟨h0, by linarith⟩, h1, ?_⟩
    rw [eta_incerta h0 (by linarith)]
    linarith

/-- O custo em função da segunda meta: `c*(s) = -min(1, 4(1-s))`. -/
theorem custo_par {s : ℝ} (hs : s ≤ 1) : custoRC par (poliedro A d) ![-1] ![1 / 2, s]
    = ((-min 1 (4 * (1 - s)) : ℝ) : EReal) :=
  custo_eq (mem_par.2 ⟨le_min zero_le_one (by linarith), min_le_left _ _, min_le_right _ _⟩)
    fun _ ht => le_min (mem_par.1 ht).2.1 (mem_par.1 ht).2.2

/-- As hipóteses de `OtimoRegular` em `x* = 1`, metas `1/2` e `3/4`. -/
theorem regular_par : OtimoRegular par A d ![-1] ![1 / 2, 3 / 4] ![1] where
  ortante y hy i := by rw [Subsingleton.elim i 0]; exact ((mem_X y).1 hy).1
  meta_mem j := by fin_cases j <;> norm_num
  otimo := by
    refine ⟨mem_par.2 (by norm_num), fun y hy => ?_⟩
    rw [um_var y] at hy
    simpa using (mem_par.1 hy).2.1
  estrito := by
    refine ⟨![1 / 2], by rw [mem_X]; norm_num, Fin.forall_fin_two.2 ⟨Or.inl ?_, Or.inr ?_⟩⟩
    · simp [par, certa, linha, Restricao.supZ]; norm_num
    · simp only [par, Matrix.cons_val_one, Matrix.cons_val_zero, Restricao.psi]
      rw [EZpos_incerta (by norm_num) (by norm_num), supZ_incerta]
      norm_num
  genuina := by
    refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => Or.inr ?_⟩
    · simp only [par, Matrix.cons_val_zero] at h
      rw [eta_certa_um le_rfl] at h
      norm_num at h
    · norm_num [par, incerta, linha]

/-- O ótimo é único. -/
theorem otimo_unico (y : Fin 1 → ℝ) (hy : Otimo par (poliedro A d) ![-1] ![1 / 2, 3 / 4] y) :
    y = ![1] := by
  have h1 := hy.1
  rw [um_var y] at h1
  have h2 := hy.2 ![1] regular_par.otimo.1
  simp at h2
  rw [um_var y, le_antisymm (mem_par.1 h1).2.1 h2]

/-- Os multiplicadores existem e são únicos: `λ = (0, 4)`, `μ = 0`. -/
theorem multiplicadores_par (lam : Fin 2 → ℝ) (mu : Fin 2 → ℝ) :
    Multiplicadores par A d ![-1] ![1 / 2, 3 / 4] ![1] lam mu ↔ lam = ![0, 4] ∧ mu = 0 := by
  have he : incerta.eta ![1] = 3 / 4 := by
    rw [eta_incerta (by norm_num) (by norm_num)]; norm_num
  constructor
  · intro h
    have hl : lam 0 = 0 := by
      by_contra hc
      have := h.lam_ativa 0 hc
      simp only [par, Matrix.cons_val_zero] at this
      rw [eta_certa_um le_rfl] at this
      norm_num at this
    have h0 : mu 0 = 0 := by
      by_contra hc
      have := h.mu_ativa 0 hc
      norm_num [A, d] at this
    have h1 : mu 1 = 0 := by
      by_contra hc
      have := h.mu_ativa 1 hc
      norm_num [A, d] at this
    have hs := h.estacionaria 0
    simp only [Fin.sum_univ_two, hl, h0, h1, par, Matrix.cons_val_zero, Matrix.cons_val_one,
      exposicao_incerta] at hs
    norm_num [incerta, linha] at hs
    have hl1 : lam 1 = 4 := by linarith
    constructor
    · ext j; fin_cases j <;> simp [hl, hl1]
    · ext l; fin_cases l <;> simp [h0, h1]
  · rintro ⟨rfl, rfl⟩
    refine ⟨Fin.forall_fin_two.2 (by norm_num), Fin.forall_fin_two.2 ⟨by simp, fun _ => ?_⟩,
      fun _ => le_rfl, fun _ h => absurd rfl h, fun i => ?_⟩
    · simpa [par] using he
    · rw [Subsingleton.elim i 0]
      simp only [Fin.sum_univ_two, par, Matrix.cons_val_zero, Matrix.cons_val_one,
        exposicao_incerta]
      norm_num [incerta, linha]

/-- As derivadas laterais do custo em `3/4` são `0` à esquerda e `4` à direita. -/
theorem derivadas_laterais :
    HasDerivWithinAt (fun s => (custoRC par (poliedro A d) ![-1] ![1 / 2, s]).toReal) 0
        (Iic (3 / 4)) (3 / 4) ∧
      HasDerivWithinAt (fun s => (custoRC par (poliedro A d) ![-1] ![1 / 2, s]).toReal) 4
        (Ici (3 / 4)) (3 / 4) := by
  constructor
  · refine (hasDerivWithinAt_const (3 / 4 : ℝ) (Iic (3 / 4)) (-1 : ℝ)).congr_of_mem
      (fun s hs => ?_) self_mem_Iic
    have hs' : s ≤ 3 / 4 := hs
    rw [custo_par (by linarith), EReal.toReal_coe, min_eq_left (by linarith)]
  · have h : HasDerivWithinAt (fun s : ℝ => -(4 * (1 - s))) 4 (Ici (3 / 4)) (3 / 4) := by
      have h4 : HasDerivAt (fun s : ℝ => 4 * s - 4) 4 (3 / 4) := by
        simpa using ((hasDerivAt_id (3 / 4 : ℝ)).const_mul 4).sub_const 4
      exact h4.hasDerivWithinAt.congr (fun s _ => by ring) (by ring)
    have hv : Ici (3 / 4 : ℝ) ∩ Iio 1 ∈ 𝓝[Ici (3 / 4)] (3 / 4 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
    refine h.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hv] with s hs
      have h1 : 3 / 4 ≤ s := hs.1
      rw [custo_par (le_of_lt hs.2), EReal.toReal_coe, min_eq_right (by linarith)]
    · rw [custo_par (by norm_num), EReal.toReal_coe, min_eq_right (by norm_num)]

theorem custo_nao_derivavel :
    ¬ DifferentiableAt ℝ (fun s => (custoRC par (poliedro A d) ![-1] ![1 / 2, s]).toReal)
      (3 / 4) := by
  intro h
  have h1 := (uniqueDiffWithinAt_Iic (3 / 4 : ℝ)).eq_deriv _ derivadas_laterais.1
    h.hasDerivAt.hasDerivWithinAt
  have h2 := (uniqueDiffWithinAt_Ici (3 / 4 : ℝ)).eq_deriv _ derivadas_laterais.2
    h.hasDerivAt.hasDerivWithinAt
  linarith

/-- **Sem a mesma hipótese, a regra de preço pode falhar**: num ótimo que cumpre `OtimoRegular`, com
plano único e multiplicadores únicos, `∂c*/∂τ_j = λ_j sup Z_j(x*)` pode falhar; no contraexemplo a
derivada nem existe. A derivada parcial em `τ_j` é a de `s ↦ c*(τ com τ_j = s)`. -/
theorem preco_falso :
    ¬ ∀ (k m n : ℕ) (cs : Fin m → Restricao n) (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
      (v : Fin n → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin k → ℝ),
      OtimoRegular cs A d v τ x → (∀ y, Otimo cs (poliedro A d) v τ y → y = x) →
      Multiplicadores cs A d v τ x lam mu →
      (∀ lam' mu', Multiplicadores cs A d v τ x lam' mu' → lam' = lam ∧ mu' = mu) →
      ∀ j, HasDerivAt (fun s => (custoRC cs (poliedro A d) v (Function.update τ j s)).toReal)
        (lam j * (cs j).supZ x) (τ j) := by
  intro h
  have h1 := h 2 2 1 par A d ![-1] ![1 / 2, 3 / 4] ![1] ![0, 4] 0 regular_par otimo_unico
    ((multiplicadores_par _ _).2 ⟨rfl, rfl⟩) (fun lam' mu' => (multiplicadores_par lam' mu').1) 1
  have e : ∀ s : ℝ, Function.update ![1 / 2, 3 / 4] (1 : Fin 2) s = ![1 / 2, s] := by
    intro s; ext j; fin_cases j <;> simp
  simp only [e] at h1
  exact custo_nao_derivavel h1.differentiableAt

/-! ## Estreitar um intervalo pode piorar -/

/-- `a x ≤ 0` com `a ∈ [1-r, 1+r]`: em `x = 1`, `Z = 1 + r U` com `U` uniforme em `[-1, 1]`. -/
def faixa (r : ℝ) (hr : 0 ≤ r) : Restricao 1 := linha (1 - r) (1 + r) 0 0 (by linarith) le_rfl

theorem faixa_valores {r t : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < t) :
    (faixa r hr).EZpos ![t] = t ∧ (faixa r hr).eta ![t] = r / (1 + r) := by
  have h1 : 0 ≤ (1 - r) * t - 0 := by nlinarith
  constructor
  · rw [Restricao.EZpos_de_falha_certa _ (by simpa using ht.le) (by simpa [faixa, linha] using h1)]
    simp [faixa, linha]
  · rw [faixa, eta_linha _ _ ht.le h1 (by nlinarith)]
    have : 1 + r ≠ 0 := by linarith
    field_simp
    ring

/-- **Estreitar um intervalo pode baixar a nota e tornar `RC(τ)` inviável.** A caixa com raio `1/4`
está dentro da de raio `1/2` e a violação média em `x = 1` é a mesma, `1`; mas a nota cai de `1/3`
para `1/5`, porque o pior caso diminui. Com `X = [1,2]`, custo `x` e meta `1/3`, o custo ótimo passa
de `1` a `+∞`. Estreitar nunca aumenta a violação média (`∂φ/∂r ≥ 0`), mas isso não basta para a
nota. -/
theorem estreitar_piora :
    (faixa (1 / 4) (by norm_num)).caixa ⊆ (faixa (1 / 2) (by norm_num)).caixa ∧
    (faixa (1 / 4) (by norm_num)).EZpos ![1] = 1 ∧ (faixa (1 / 2) (by norm_num)).EZpos ![1] = 1 ∧
    (faixa (1 / 4) (by norm_num)).eta ![1] = 1 / 5 ∧
    (faixa (1 / 2) (by norm_num)).eta ![1] = 1 / 3 ∧
    custoRC (fun _ : Fin 1 => faixa (1 / 2) (by norm_num)) (Icc ![1] ![2]) ![1] (fun _ => 1 / 3)
      = ((1 : ℝ) : EReal) ∧
    custoRC (fun _ : Fin 1 => faixa (1 / 4) (by norm_num)) (Icc ![1] ![2]) ![1] (fun _ => 1 / 3)
      = ⊤ := by
  have hI : ∀ x : Fin 1 → ℝ, x ∈ Icc ![(1 : ℝ)] ![2] ↔ 1 ≤ x 0 ∧ x 0 ≤ 2 := by
    intro x; simp [Pi.le_def]
  refine ⟨?_, (faixa_valores _ (by norm_num) one_pos).1, (faixa_valores _ (by norm_num) one_pos).1,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨fun i => ?_, hb⟩
    have := ha i
    simp only [faixa, linha, mem_Icc] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · rw [(faixa_valores _ (by norm_num) one_pos).2]; norm_num
  · rw [(faixa_valores _ (by norm_num) one_pos).2]; norm_num
  · refine le_antisymm ((iInf₂_le ![1] ⟨(hI _).2 (by norm_num), by simp, fun _ => ?_⟩).trans_eq
      (by simp)) (le_iInf₂ fun x hx => ?_)
    · rw [EReal.coe_le_coe_iff]
      simpa using ((hI x).1 hx.1).1
    · rw [(faixa_valores _ (by norm_num) one_pos).2]; norm_num
  · refine iInf₂_eq_top.2 fun x hx => ?_
    have h1 := ((hI x).1 hx.1).1
    have h2 := hx.2.2 0
    rw [um_var x, (faixa_valores _ (by norm_num) (by linarith)).2] at h2
    norm_num at h2

end ContraRC

end Hardness
