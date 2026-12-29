/-
# `λ` único não basta para a regra de preço

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Observação `rem:opt-duals`.
Minimize `-a` em `(a, y) ∈ [0,2] × [1,2]`, com `Z = a - 1 + y U`, `U` uniforme em `[0,1]`, meta
`1/2`. Todas as hipóteses de `kkt` valem e os multiplicadores são únicos (`λ = 2`, `μ = 0`), mas
todo `(1, y)` é ótimo, `λ sup Z = 2y` depende de qual se escolhe, e o custo tem derivada `4` à
esquerda e `2` à direita. O Teorema `thm:opt-price` pede também o plano ótimo único; aqui se vê que
não se pode simplesmente retirar essa hipótese.
-/
import Hardness.Preco

open MeasureTheory Set Filter Topology

namespace Hardness

namespace PrecoContra

open Preco

/-- `a + c y ≤ 1` com `c ∈ [0,1]`. -/
def r : Restricao 2 where
  lo := ![1, 0]
  hi := ![1, 1]
  bLo := 1
  bHi := 1
  lo_le_hi i := by fin_cases i <;> norm_num
  bLo_le_bHi := le_rfl

/-- `0 ≤ a ≤ 2` e `1 ≤ y ≤ 2`. -/
def A : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
def d : Fin 4 → ℝ := ![2, 0, 2, -1]

theorem mem_X (x : Fin 2 → ℝ) : x ∈ poliedro A d ↔ (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 := by
  simp only [poliedro, A, d, mem_ofPred_eq, Fin.forall_fin_succ, Fin.sum_univ_two]
  simp
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h1⟩, h4, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩

theorem duas (x : Fin 2 → ℝ) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl

theorem Z_r (a y : ℝ) (u : Fin 3 → ℝ) : r.Z ![a, y] u = a - 1 + y * u 2 := by
  simp [Restricao.Z, Restricao.coef, Restricao.rhs, r, Fin.sum_univ_two]; ring

theorem supZ_r (a y : ℝ) : r.supZ ![a, y] = a - 1 + y := by
  simp [Restricao.supZ, r, Fin.sum_univ_two]; ring

theorem EZpos_alto {a y : ℝ} (ha : 1 ≤ a) (hy : 0 ≤ y) : r.EZpos ![a, y] = a - 1 + y / 2 := by
  rw [r.EZpos_de_falha_certa (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp [r, Fin.sum_univ_two]; linarith)]
  simp [r, Fin.sum_univ_two]; ring

theorem EZpos_baixo {a y : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (hy : 1 ≤ y) :
    r.EZpos ![a, y] = (a - 1 + y) ^ 2 / (2 * y) := by
  have hy0 : 0 < y := by linarith
  have hc : Continuous fun s : ℝ => max (a - 1 + y * s) 0 := by fun_prop
  have h1 : r.EZpos ![a, y] = ∫ s in (0 : ℝ)..1, max (a - 1 + y * s) 0 := by
    simp only [Restricao.EZpos, Z_r]
    rw [integral_coord (k := 3) 2 (f := fun s => max (a - 1 + y * s) 0) (by fun_prop),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hb0 : 0 ≤ (1 - a) / y := div_nonneg (by linarith) hy0.le
  have hb1 : (1 - a) / y ≤ 1 := (div_le_one hy0).2 (by linarith)
  have hyb : y * ((1 - a) / y) = 1 - a := by field_simp
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := (1 - a) / y)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
    intervalIntegral.integral_congr (a := (1 - a) / y) (g := fun s => a - 1 + y * s)
      (fun s hs => ?_),
    intervalIntegral.integral_const,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · simp only [smul_eq_mul]
    field_simp
    ring
  · rw [uIcc_of_le hb1] at hs
    have := mul_le_mul_of_nonneg_left hs.1 hy0.le
    exact max_eq_left (by linarith)
  · rw [uIcc_of_le hb0] at hs
    have := mul_le_mul_of_nonneg_left hs.2 hy0.le
    exact max_eq_right (by linarith)

/-- Meta em termos de `E[Z⁺]`, em `X`. -/
theorem meta_iff {a y s : ℝ} (ha : 0 ≤ a) (hy : 1 ≤ y) (hs : s ≤ 1) :
    s ≤ r.eta ![a, y] ↔ r.EZpos ![a, y] ≤ (1 - s) * (a - 1 + y) := by
  rw [r.le_eta_iff (fun i => by fin_cases i <;> simp <;> linarith) hs, Restricao.beta, supZ_r,
    max_eq_left (by linarith)]

theorem mem_F {a y s : ℝ} (hs : s ≤ 1) :
    ![a, y] ∈ viavelRC (fun _ : Fin 1 => r) (poliedro A d) (fun _ => s) ↔
      ((0 ≤ a ∧ a ≤ 2) ∧ 1 ≤ y ∧ y ≤ 2) ∧ r.EZpos ![a, y] ≤ (1 - s) * (a - 1 + y) := by
  constructor
  · rintro ⟨h1, -, h2⟩
    have h1' := (mem_X _).1 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1'
    exact ⟨h1', (meta_iff h1'.1.1 h1'.2.1 hs).1 (h2 0)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_X _).2 (by simpa using h1), fun i => by fin_cases i <;> simp <;> linarith [h1.1.1, h1.2.1],
      fun _ => (meta_iff h1.1.1 h1.2.1 hs).2 h2⟩

/-- Meta `s ≥ 1/2`: o primeiro coordenado não passa de `2 - 2s`. -/
theorem teto_direita {a y s : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1)
    (h : ![a, y] ∈ viavelRC (fun _ : Fin 1 => r) (poliedro A d) fun _ => s) : a ≤ 2 - 2 * s := by
  obtain ⟨⟨⟨h0, h2⟩, h1, h3⟩, hm⟩ := (mem_F hs1).1 h
  rcases le_total a 1 with ha | ha
  · rw [EZpos_baixo h0 ha h1, div_le_iff₀ (by linarith)] at hm
    rcases (show 0 ≤ a - 1 + y by linarith).lt_or_eq with hg | hg
    · have : a - 1 + y ≤ (1 - s) * (2 * y) := by
        by_contra hc
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) hg]
      nlinarith
    · nlinarith
  · rw [EZpos_alto ha (by linarith)] at hm
    have : a ≤ 1 := by nlinarith
    nlinarith

/-- Meta `s ≤ 1/2`: o teto é `1/s - 1`. -/
theorem teto_esquerda {a y s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 2)
    (h : ![a, y] ∈ viavelRC (fun _ : Fin 1 => r) (poliedro A d) fun _ => s) : a ≤ 1 / s - 1 := by
  obtain ⟨⟨⟨h0, h2⟩, h1, h3⟩, hm⟩ := (mem_F (by linarith)).1 h
  have hs2 : a + 1 ≤ 1 / s ↔ (a + 1) * s ≤ 1 := le_div_iff₀ hs0
  suffices (a + 1) * s ≤ 1 by linarith [hs2.2 this]
  rcases le_total a 1 with ha | ha
  · nlinarith
  · rw [EZpos_alto ha (by linarith)] at hm
    nlinarith

theorem custo_dois {s T y : ℝ}
    (hT : ![T, y] ∈ viavelRC (fun _ : Fin 1 => r) (poliedro A d) fun _ => s)
    (hmax : ∀ a y, ![a, y] ∈ viavelRC (fun _ : Fin 1 => r) (poliedro A d) (fun _ => s) → a ≤ T) :
    custoRC (fun _ : Fin 1 => r) (poliedro A d) ![-1, 0] (fun _ => s) = ((-T : ℝ) : EReal) := by
  refine le_antisymm ((iInf₂_le _ hT).trans_eq (by simp [Fin.sum_univ_two])) (le_iInf₂ fun x hx => ?_)
  rw [duas x] at hx ⊢
  have := hmax _ _ hx
  rw [EReal.coe_le_coe_iff]
  simpa [Fin.sum_univ_two] using this

theorem custo_direita {s : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) :
    custoRC (fun _ : Fin 1 => r) (poliedro A d) ![-1, 0] (fun _ => s)
      = ((-(2 - 2 * s) : ℝ) : EReal) := by
  refine custo_dois (y := 1) ((mem_F hs1).2 ⟨by constructor <;> constructor <;> linarith, ?_⟩)
    fun _ _ h => teto_direita hs hs1 h
  rw [EZpos_baixo (by linarith) (by linarith) le_rfl]
  nlinarith

theorem custo_esquerda {s : ℝ} (hs0 : 1 / 3 ≤ s) (hs : s ≤ 1 / 2) :
    custoRC (fun _ : Fin 1 => r) (poliedro A d) ![-1, 0] (fun _ => s)
      = ((-(1 / s - 1) : ℝ) : EReal) := by
  have h0 : 0 < s := by linarith
  have h1 : 2 ≤ 1 / s := by rw [le_div_iff₀ h0]; linarith
  have h2 : 1 / s ≤ 3 := by rw [div_le_iff₀ h0]; linarith
  have h3 : s * (1 / s) = 1 := by field_simp
  refine custo_dois (y := 2) ((mem_F (by linarith)).2
    ⟨by constructor <;> constructor <;> linarith, ?_⟩) fun _ _ h => teto_esquerda h0 hs h
  rw [EZpos_alto (by linarith) (by norm_num)]
  nlinarith

/-- Todo `(1, y)`, `1 ≤ y ≤ 2`, é ótimo: o plano ótimo não é único. -/
theorem todos_otimos {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) :
    Otimo (fun _ : Fin 1 => r) (poliedro A d) ![-1, 0] (fun _ => 1 / 2) ![1, y] := by
  refine ⟨(mem_F (by norm_num)).2 ⟨⟨by norm_num, h1, h2⟩, ?_⟩, fun x hx => ?_⟩
  · rw [EZpos_alto le_rfl (by linarith)]; linarith
  · rw [duas x] at hx ⊢
    have := teto_direita le_rfl (by norm_num) hx
    simp [Fin.sum_univ_two]; linarith

theorem genuina_r {a y : ℝ} (hy : 0 < y) : r.Genuina ![a, y] := Or.inl ⟨1, by simpa [r] using hy⟩

theorem regular {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) :
    OtimoRegularCorrigido (fun _ : Fin 1 => r) A d ![-1, 0] (fun _ => 1 / 2) ![1, y] where
  ortante x hx i := by
    have := (mem_X x).1 hx
    fin_cases i
    · exact this.1.1
    · exact zero_le_one.trans this.2.1
  meta_mem _ := by norm_num
  otimo := todos_otimos h1 h2
  estrito := ⟨![1 / 2, 1], (mem_X _).2 (by norm_num), fun _ => Or.inr (by
    rw [Restricao.psi, EZpos_baixo (by norm_num) (by norm_num) le_rfl, supZ_r]; norm_num)⟩
  genuina _ _ := genuina_r (by linarith)

/-- Em `(1, y)` a restrição falha quase certamente, e a linha de exposição é a média `(1, 1/2)`. -/
theorem exposicao_r {y : ℝ} (hy : 0 < y) :
    r.exposicao ![1, y] 0 = 1 ∧ r.exposicao ![1, y] 1 = 1 / 2 := by
  have hS : {u : Fin 3 → ℝ | 0 < r.Z ![1, y] u} =ᵐ[cubo 3] univ := by
    rw [ae_eq_univ, ← mem_ae_iff]
    filter_upwards [ae_mem_cubo, r.Z_ne_zero_ae (genuina_r (a := 1) hy)] with u hu hne
    refine lt_of_le_of_ne ?_ (Ne.symm hne)
    rw [Z_r]
    have := mul_nonneg hy.le (hu 2).1
    linarith
  have h0 : ∀ u : Fin 3 → ℝ, r.coef u 0 = 1 := fun u => by simp [Restricao.coef, r]
  have h1 : ∀ u : Fin 3 → ℝ, r.coef u 1 = u 2 := fun u => by simp [Restricao.coef, r]
  constructor
  · rw [Restricao.exposicao, setIntegral_congr_set hS, setIntegral_univ]
    simp [h0]
  · rw [Restricao.exposicao, setIntegral_congr_set hS, setIntegral_univ]
    simp only [h1]
    rw [integral_coord (k := 3) 2 (f := fun t => t) (by fun_prop), integral_id_Icc]

/-- Os multiplicadores são únicos em todo plano ótimo `(1, y)`: `λ = 2`, `μ = 0`. -/
theorem multiplicadores_unicos {y : ℝ} (hy : 0 < y) {lam : Fin 1 → ℝ} {mu : Fin 4 → ℝ}
    (h : Multiplicadores (fun _ : Fin 1 => r) A d ![-1, 0] (fun _ => 1 / 2) ![1, y] lam mu) :
    lam = (fun _ => 2) ∧ mu = 0 := by
  have m0 : mu 0 = 0 := by
    by_contra hc
    have := h.mu_ativa 0 hc
    norm_num [A, d, Fin.sum_univ_two] at this
  have m1 : mu 1 = 0 := by
    by_contra hc
    have := h.mu_ativa 1 hc
    norm_num [A, d, Fin.sum_univ_two] at this
  have e0 := h.estacionaria 0
  have e1 := h.estacionaria 1
  simp only [Fin.sum_univ_one, Fin.sum_univ_four, (exposicao_r hy).1, (exposicao_r hy).2, m0, m1]
    at e0 e1
  simp [r, A] at e0 e1
  -- `y ≤ 2` e `y ≥ 1` não podem ser ativas ao mesmo tempo
  have h23 : mu 2 = mu 3 := by linarith
  have m2 : mu 2 = 0 := by
    by_contra hc
    have k2 := h.mu_ativa 2 hc
    have k3 := h.mu_ativa 3 (h23 ▸ hc)
    simp [A, d, Fin.sum_univ_two] at k2 k3
    linarith
  constructor
  · ext j
    rw [Subsingleton.elim j 0]
    linarith
  · ext l
    fin_cases l
    exacts [m0, m1, m2, h23 ▸ m2]

/-- **As derivadas laterais são `4` à esquerda e `2` à direita** da meta `1/2`. -/
theorem laterais :
    HasDerivWithinAt (fun s => (custoRC (fun _ : Fin 1 => r) (poliedro A d) ![-1, 0]
        fun _ => s).toReal) 4 (Iic (1 / 2)) (1 / 2) ∧
      HasDerivWithinAt (fun s => (custoRC (fun _ : Fin 1 => r) (poliedro A d) ![-1, 0]
        fun _ => s).toReal) 2 (Ici (1 / 2)) (1 / 2) := by
  constructor
  · have h : HasDerivAt (fun s : ℝ => -(1 / s - 1)) 4 (1 / 2) := by
      have h1 := ((hasDerivAt_inv (x := (1 / 2 : ℝ)) (by norm_num)).sub_const 1).fun_neg
      have e : (fun s : ℝ => -(1 / s - 1)) = fun s : ℝ => -(s⁻¹ - 1) := by
        funext s; rw [one_div]
      rw [e]
      exact h1.congr_deriv (by norm_num)
    have hv : Iic (1 / 2 : ℝ) ∩ Ioi (1 / 3) ∈ 𝓝[Iic (1 / 2)] (1 / 2 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num)))
    refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hv] with s hs
      rw [custo_esquerda (le_of_lt hs.2) hs.1, EReal.toReal_coe]
    · rw [custo_esquerda (by norm_num) le_rfl, EReal.toReal_coe]
  · have h : HasDerivAt (fun s : ℝ => -(2 - 2 * s)) 2 (1 / 2) := by
      have h1 := (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 2).fun_neg
      simpa using h1
    have hv : Ici (1 / 2 : ℝ) ∩ Iio 1 ∈ 𝓝[Ici (1 / 2)] (1 / 2 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
    refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hv] with s hs
      rw [custo_direita hs.1 (le_of_lt hs.2), EReal.toReal_coe]
    · rw [custo_direita le_rfl (by norm_num), EReal.toReal_coe]

/-- **`λ` único não basta**: mesmo com as hipóteses de `kkt` e com `λ` e `μ`
únicos, o custo pode não ter derivada. Falta o plano ótimo ser único. -/
theorem preco_so_multiplicador_falso :
    ¬ ∀ (k m n : ℕ) (cs : Fin m → Restricao n) (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
      (v : Fin n → ℝ) (τ : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin k → ℝ),
      OtimoRegularCorrigido cs A d v τ x → Multiplicadores cs A d v τ x lam mu →
      (∀ lam' mu', Multiplicadores cs A d v τ x lam' mu' → lam' = lam ∧ mu' = mu) →
      ∀ j, DifferentiableAt ℝ
        (fun s => (custoRC cs (poliedro A d) v (Function.update τ j s)).toReal) (τ j) := by
  intro h
  have hreg := regular (y := 3 / 2) (by norm_num) (by norm_num)
  obtain ⟨lam, mu, hm⟩ := hreg.existe
  have hy : (0 : ℝ) < 3 / 2 := by norm_num
  have h1 := h 4 1 2 _ A d _ _ _ lam mu hreg hm (fun lam' mu' h' => by
    rw [(multiplicadores_unicos hy h').1, (multiplicadores_unicos hy h').2,
      (multiplicadores_unicos hy hm).1, (multiplicadores_unicos hy hm).2]
    exact ⟨rfl, rfl⟩) 0
  have e : ∀ s : ℝ, Function.update (fun _ : Fin 1 => (1 / 2 : ℝ)) 0 s = fun _ => s := by
    intro s; ext j; rw [Subsingleton.elim j 0]; simp
  simp only [e] at h1
  have h2 := (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ laterais.1
    h1.hasDerivAt.hasDerivWithinAt
  have h3 := (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ laterais.2
    h1.hasDerivAt.hasDerivWithinAt
  linarith

end PrecoContra

end Hardness
