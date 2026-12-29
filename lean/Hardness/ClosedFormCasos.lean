/-
# Fórmula fechada: um e dois termos incertos, e exemplos

Fonte: `docs/Study_of_hardness/main.tex`, eqs. `cdf_irwinhall` e `eq:intF`.

1. `Uma`: `Z` uniforme em `[L, L+r]`, em qualquer espaço de probabilidade;
2. `Restricao.*_um`: restrição com um termo incerto, em todos os casos de sinal;
3. `Restricao.*_dois`: restrição com dois termos incertos, larguras quaisquer;
4. exemplos numéricos, que também mostram que as hipóteses são satisfeitas.
-/
import Hardness.ClosedForm

open MeasureTheory Set

namespace Hardness

theorem numIH_um {ι : Type*} (r : ι → ℝ) (k : ι) (q : ℕ) (t : ℝ) :
    numIH r {k} q t = max t 0 ^ q - max (t - r k) 0 ^ q := by
  classical
  rw [← insert_empty_eq, numIH_insert r (by simp)]
  simp

theorem numIH_dois {ι : Type*} [DecidableEq ι] (r : ι → ℝ) {k l : ι} (h : k ≠ l) (q : ℕ) (t : ℝ) :
    numIH r {k, l} q t = max t 0 ^ q - max (t - r k) 0 ^ q - max (t - r l) 0 ^ q
      + max (t - r k - r l) 0 ^ q := by
  rw [numIH_insert r (by simpa using h), numIH_um, numIH_um]
  ring

/-! ## Uma uniforme em `[L, L+r]` -/

namespace Uma

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {L r : ℝ}

theorem lei (hr : 0 < r) (hlei : P.map Z = uniforme L (L + r)) :
    P.map Z = ((volume : Measure ℝ).restrict (Icc 0 1)).map fun s => L + r * s := by
  rw [hlei, ← map_uniforme (by linarith)]
  simp

/-- **Distribuição de uma uniforme em `[L, L+r]`**, `r > 0`: `0` até `L`, reta de inclinação `1/r`,
`1` a partir de `L+r`. É `cdf_irwinhall` com `K = 1` (proofs/06, "Sanity check").
A hipótese é sobre a lei de `Z`, em qualquer espaço. -/
theorem F (hr : 0 < r) (hZ : AEMeasurable Z P) (hlei : P.map Z = uniforme L (L + r)) (t : ℝ) :
    P.real {ω | Z ω ≤ t} = if t ≤ L then 0 else if t ≤ L + r then (t - L) / r else 1 := by
  have h1 : P.real {ω | Z ω ≤ t} = (P.map Z).real (Iic t) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hZ measurableSet_Iic]
    rfl
  have h2 : (P.map Z).real (Iic t) =
      ∫ s in Icc (0 : ℝ) 1, (if 0 ≤ (t - L) - r * s then (1 : ℝ) else 0) := by
    have hm : MeasurableSet {s : ℝ | L + r * s ≤ t} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [lei hr hlei, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    change (volume.restrict (Icc (0 : ℝ) 1)).real {s : ℝ | L + r * s ≤ t} = _
    rw [← integral_indicator_one hm]
    congr 1
    ext s
    have : (0 ≤ t - L - r * s) ↔ L + r * s ≤ t := by constructor <;> intro h <;> linarith
    simp [indicator_apply, this]
  rw [h1, h2, prob_uma hr]
  split_ifs with h h'
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp; ring

/-- **Chance de falha com uma uniforme**, em todos os casos de sinal. -/
theorem p [IsProbabilityMeasure P] (hr : 0 < r) (hZ : AEMeasurable Z P)
    (hlei : P.map Z = uniforme L (L + r)) :
    P.real {ω | 0 < Z ω} = if 0 ≤ L then 1 else if 0 ≤ L + r then (L + r) / r else 0 := by
  have h := measureReal_add_measureReal_compl₀ (μ := P) (hZ.nullMeasurableSet_preimage
    (measurableSet_Iic (a := (0 : ℝ))))
  have h1 : (Z ⁻¹' Iic 0)ᶜ = {ω | 0 < Z ω} := by ext; simp
  have h2 : Z ⁻¹' Iic 0 = {ω | Z ω ≤ 0} := rfl
  rw [h1, h2, F hr hZ hlei, probReal_univ] at h
  split_ifs at h ⊢
  · linarith
  · have : (L + r) / r = 1 - (0 - L) / r := by field_simp; ring
    linarith
  · linarith

/-- **Violação média com uma uniforme**, em todos os casos de sinal: `L + r/2`, `(L+r)²/(2r)` ou
`0`. -/
theorem EZpos (hr : 0 < r) (hZ : AEMeasurable Z P) (hlei : P.map Z = uniforme L (L + r)) :
    ∫ ω, max (Z ω) 0 ∂P =
      if 0 ≤ L then L + r / 2 else if 0 ≤ L + r then (L + r) ^ 2 / (2 * r) else 0 := by
  have h1 : ∫ ω, max (Z ω) 0 ∂P = ∫ z, max z 0 ∂(P.map Z) :=
    (integral_map hZ (f := fun z => max z 0) (by fun_prop)).symm
  have h2 := formaIH_passo (fun _ : Unit => -r) (A := ∅) (a := ()) (by simp) (by linarith)
    (le_refl 1) L
  rw [insert_empty_eq, formaIH, numIH_um] at h2
  simp only [formaIH, numIH_empty, Finset.prod_empty, Finset.prod_singleton, pow_one,
    Nat.factorial, Nat.cast_one, mul_one, div_one, neg_mul, sub_neg_eq_add] at h2
  rw [h1, lei hr hlei, integral_map (by fun_prop) (by fun_prop), h2]
  push_cast
  split_ifs with h h'
  · rw [max_eq_left h, max_eq_left (by linarith)]
    field_simp; ring
  · rw [max_eq_right (by linarith), max_eq_left h']
    field_simp; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp

/-- **Nota com uma uniforme**, em todos os casos de sinal, com `β = max(L+r, 0)`: a nota
`∫₀¹ P(Z ≤ αβ) dα` é `r/(2(L+r))` se `L ≥ 0`, `1 - (L+r)/(2r)` se
`L < 0 < L+r` e `1` se `L+r ≤ 0`. -/
theorem eta [IsProbabilityMeasure P] (hr : 0 < r) (hZ : AEMeasurable Z P)
    (hlei : P.map Z = uniforme L (L + r)) :
    ∫ α in (0 : ℝ)..1, P.real {ω | Z ω ≤ α * max (L + r) 0} =
      if 0 ≤ L then r / (2 * (L + r)) else if 0 < L + r then 1 - (L + r) / (2 * r) else 1 := by
  rcases le_or_gt (L + r) 0 with hb | hb
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), max_eq_right hb]
    have : P.real {ω | Z ω ≤ 0} = 1 := by
      rw [F hr hZ hlei, ite_eq_right (by linarith)]
      split_ifs with h
      · have : L + r = 0 := le_antisymm hb h
        rw [div_eq_one_iff_eq hr.ne']; linarith
      · rfl
    simp [this]
  · rw [max_eq_left hb.le]
    have hF : ∀ t, P.real {ω | Z ω ≤ t} = formaIH (fun _ : Unit => r) {()} 1 (t - L) := by
      intro t
      rw [F hr hZ hlei, formaIH, numIH_um]
      simp only [pow_one, Nat.factorial, Finset.prod_singleton, Nat.cast_one, mul_one, one_mul]
      split_ifs with h h'
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        field_simp; ring
    have h2 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
      (fun t => P.real {ω | Z ω ≤ t}) hb.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at h2
    rw [h2]
    simp only [hF]
    rw [intervalIntegral.integral_comp_sub_right (fun s => formaIH _ _ _ s) L,
      integral_formaIH _ _ le_rfl]
    simp only [formaIH, numIH_um, Finset.prod_singleton, Nat.factorial]
    rw [show L + r - L = r by ring, sub_self, max_self, max_eq_left hr.le]
    push_cast
    split_ifs with h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      field_simp; ring

/-- Exemplo: `Z` uniforme em `[-40, 40]` tem `F(20) = 3/4`, `p = 1/2`, `E[Z⁺] = 10`, nota `3/4`. -/
example (hZ : AEMeasurable Z P) [IsProbabilityMeasure P]
    (hlei : P.map Z = uniforme (-40) (-40 + 80)) :
    P.real {ω | Z ω ≤ 20} = 3 / 4 ∧ P.real {ω | 0 < Z ω} = 1 / 2 ∧ ∫ ω, max (Z ω) 0 ∂P = 10 ∧
      ∫ α in (0 : ℝ)..1, P.real {ω | Z ω ≤ α * max (-40 + 80) 0} = 3 / 4 := by
  rw [F (by norm_num) hZ hlei, p (by norm_num) hZ hlei, EZpos (by norm_num) hZ hlei,
    eta (by norm_num) hZ hlei]
  norm_num

/-- A hipótese do exemplo é satisfeita: `s ↦ -40 + 80 s` em `[0,1]`. -/
example : ((volume : Measure ℝ).restrict (Icc 0 1)).map (fun s => -40 + 80 * s) =
    uniforme (-40) (-40 + 80) := by
  rw [← map_uniforme (by norm_num)]
  norm_num

end Uma

/-! ## Restrição com um termo incerto -/

namespace Restricao

variable {n : ℕ} (c : Restricao n) (x : Fin n → ℝ)

theorem supZ_um {k : Fin (n + 1)} (h1 : c.incertos x = {k}) :
    c.supZ x = c.infZ x + c.larg x k := by
  rw [supZ_eq, ← soma_ativos]
  congr 1
  have : ativos (c.larg x) = {k} := h1
  simp [this]

theorem larg_pos (hx : ∀ i, 0 ≤ x i) {k : Fin (n + 1)} (h : k ∈ c.incertos x) : 0 < c.larg x k :=
  lt_of_le_of_ne (c.larg_nonneg hx k) (Ne.symm (mem_ativos.1 h))

/-- **Um termo incerto só: `Z` é uniforme em `[L, L+r]`**, `L = Σ lo_i x_i - bHi`, `r` a largura do
termo `k` (o lado direito, `k = 0`, ou um coeficiente, `k = i+1`). -/
theorem lei_um (hx : ∀ i, 0 ≤ x i) {k : Fin (n + 1)} (h1 : c.incertos x = {k}) :
    (cubo (n + 1)).map (c.Z x) = uniforme (c.infZ x) (c.infZ x + c.larg x k) := by
  have hr : 0 < c.larg x k := c.larg_pos x hx (by simp [h1])
  have hp : IsProbabilityMeasure (uniforme (c.infZ x) (c.infZ x + c.larg x k)) := by
    rw [← map_uniforme (by linarith)]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure ((cubo (n + 1)).map (c.Z x)) :=
    (Measure.isProbabilityMeasure_map_iff (c.continuous_Z x).aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply (c.continuous_Z x).measurable measurableSet_Iic]
  change (cubo (n + 1)).real {u | c.Z x u ≤ t} = _
  have hU := Uma.F (P := uniforme (c.infZ x) (c.infZ x + c.larg x k)) (Z := id) hr aemeasurable_id
    Measure.map_id t
  change (uniforme (c.infZ x) (c.infZ x + c.larg x k)).real (Iic t) = _ at hU
  rw [hU, c.F_fechada x hx (by simp [h1]), h1, formaIH, Finset.card_singleton, numIH_um]
  simp only [pow_one, Nat.factorial, Finset.prod_singleton, Nat.cast_one, mul_one, one_mul]
  split_ifs with h h'
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp; ring

/-- **`F`, `p`, `E[Z⁺]` e a nota de uma restrição com um termo incerto**, todos os casos de sinal.
`L = infZ`, `r = larg k`. As quatro quantidades são as de `Hardness/Defs.lean`. São as eqs.
`cdf_irwinhall` e `eq:intF` com `K = 1`. -/
theorem completo_um (hx : ∀ i, 0 ≤ x i) {k : Fin (n + 1)} (h1 : c.incertos x = {k}) {L r : ℝ}
    (hL : L = c.infZ x) (hr : r = c.larg x k) :
    (∀ t, (cubo (n + 1)).real {u | c.Z x u ≤ t} =
      if t ≤ L then 0 else if t ≤ L + r then (t - L) / r else 1) ∧
    c.p x = (if 0 ≤ L then 1 else if 0 ≤ L + r then (L + r) / r else 0) ∧
    c.EZpos x = (if 0 ≤ L then L + r / 2 else if 0 ≤ L + r then (L + r) ^ 2 / (2 * r) else 0) ∧
    c.eta x =
      (if 0 ≤ L then r / (2 * (L + r)) else if 0 < L + r then 1 - (L + r) / (2 * r) else 1) := by
  subst hL hr
  have hr : 0 < c.larg x k := c.larg_pos x hx (by simp [h1])
  have hZ := (c.continuous_Z x).aemeasurable (μ := cubo (n + 1))
  have hl := c.lei_um x hx h1
  refine ⟨Uma.F hr hZ hl, Uma.p hr hZ hl, Uma.EZpos hr hZ hl, ?_⟩
  rw [← c.etaOrig_eq_eta hx, etaOrig, beta, c.supZ_um x h1]
  exact Uma.eta hr hZ hl

/-! ## Restrição com dois termos incertos -/

/-- **`F`, `p`, `E[Z⁺]` e a nota de uma restrição com dois termos incertos**, larguras `r, s > 0`
quaisquer (iguais ou não), `L = inf Z`, `S = sup Z`. São as eqs. `cdf_irwinhall`
e `eq:intF` com `K = 2`. As partes
positivas cobrem todos os casos de sinal. A nota é a de `Hardness/Defs.lean`. -/
theorem completo_dois (hx : ∀ i, 0 ≤ x i) {k l : Fin (n + 1)} (hkl : k ≠ l)
    (h2 : c.incertos x = {k, l}) {L S r s : ℝ} (hL : L = c.infZ x) (hS : S = c.supZ x)
    (hr : r = c.larg x k) (hs : s = c.larg x l) :
    (∀ t, (cubo (n + 1)).real {u | c.Z x u ≤ t} =
      (max (t - L) 0 ^ 2 - max (t - L - r) 0 ^ 2 - max (t - L - s) 0 ^ 2
        + max (t - L - r - s) 0 ^ 2) / (2 * r * s)) ∧
    c.p x = 1 - (max (-L) 0 ^ 2 - max (-L - r) 0 ^ 2 - max (-L - s) 0 ^ 2
        + max (-L - r - s) 0 ^ 2) / (2 * r * s) ∧
    c.EZpos x = (max S 0 ^ 3 - max (S - r) 0 ^ 3 - max (S - s) 0 ^ 3 + max (S - r - s) 0 ^ 3)
        / (6 * r * s) ∧
    c.eta x = (if 0 < S then 1 - (S ^ 3 - max (S - r) 0 ^ 3 - max (S - s) 0 ^ 3
        + max (S - r - s) 0 ^ 3) / (6 * r * s * S) else 1) := by
  subst hL hS hr hs
  have hne : (c.incertos x).Nonempty := by simp [h2]
  have hE := c.EZpos_fechada x
  rw [h2, Finset.card_pair hkl, formaIH, numIH_dois _ hkl, Finset.prod_pair hkl, ← mul_assoc,
    show (((2 + 1 : ℕ).factorial : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at hE
  refine ⟨fun t => ?_, ?_, hE, ?_⟩
  · rw [c.F_fechada x hx hne, h2, Finset.card_pair hkl, formaIH, numIH_dois _ hkl,
      Finset.prod_pair hkl, ← mul_assoc]
    norm_num [Nat.factorial]
  · rw [c.p_fechada x hx hne, h2, Finset.card_pair hkl, formaIH, numIH_dois _ hkl,
      Finset.prod_pair hkl, ← mul_assoc]
    norm_num [Nat.factorial]
  · have hb : 0 < c.beta x ↔ 0 < c.supZ x := by simp [beta]
    simp only [eta, hb]
    split_ifs with h
    · rw [hE, beta, max_eq_left h.le, div_div]
    · rfl

end Restricao

/-! ## Exemplos -/

/-- `K = 3` com três larguras diferentes: `P(V_1 + 2 V_2 + 3 V_3 ≤ 2) = 7/36`. -/
theorem ex3_valor :
    (cubo 3).real {v | (0 : ℝ) + ∑ k, (![1, 2, 3] : Fin 3 → ℝ) k * v k ≤ 2} = 7 / 36 := by
  rw [irwin_hall (by norm_num) _ (by intro k; fin_cases k <;> norm_num), ← formaIH_univ,
    show (Finset.univ : Finset (Fin 3)) = insert 0 {1, 2} from rfl, formaIH,
    numIH_insert _ (by decide), numIH_dois _ (by decide), numIH_dois _ (by decide),
    Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  norm_num [Nat.factorial]

/-- Plantio: `a_1 ∈ [-3,-2]`, `a_2 = -1` sem incerteza, `b = -210` sem incerteza. -/
def ex1 : Restricao 2 where
  lo := ![-3, -1]
  hi := ![-2, -1]
  bLo := -210
  bHi := -210
  lo_le_hi i := by fin_cases i <;> norm_num
  bLo_le_bHi := le_rfl

/-- O mesmo com `b ∈ [-220, -200]`: dois termos incertos e uma largura zero. -/
def ex2 : Restricao 2 where
  lo := ![-3, -1]
  hi := ![-2, -1]
  bLo := -220
  bHi := -200
  lo_le_hi i := by fin_cases i <;> norm_num
  bLo_le_bHi := by norm_num

/-- O plano dos exemplos. -/
def exx : Fin 2 → ℝ := ![80, 10]

theorem exx_nonneg (i) : 0 ≤ exx i := by fin_cases i <;> norm_num [exx]

theorem larg_dois_coef (c : Restricao 2) (x : Fin 2 → ℝ) : c.larg x =
    ![c.bHi - c.bLo, (c.hi 0 - c.lo 0) * x 0, (c.hi 1 - c.lo 1) * x 1] := by
  funext i
  fin_cases i <;> rfl

theorem ex1_incertos : ex1.incertos exx = {1} := by
  ext i
  simp only [Restricao.incertos, mem_ativos]
  fin_cases i <;> norm_num [larg_dois_coef, ex1, exx]

theorem ex2_incertos : ex2.incertos exx = {0, 1} := by
  ext i
  simp only [Restricao.incertos, mem_ativos]
  fin_cases i <;> norm_num [larg_dois_coef, ex2, exx]

/-- `K = 1`: `Z` uniforme em `[-40, 40]`, `p = 1/2`, `E[Z⁺] = 10`, nota `3/4`. -/
theorem ex1_valores : ex1.p exx = 1 / 2 ∧ ex1.EZpos exx = 10 ∧ ex1.eta exx = 3 / 4 := by
  have h := ex1.completo_um exx exx_nonneg ex1_incertos (L := -40) (r := 80)
    (by norm_num [Restricao.infZ, ex1, exx, Fin.sum_univ_two])
    (by norm_num [larg_dois_coef, ex1, exx])
  obtain ⟨-, h1, h2, h3⟩ := h
  rw [h1, h2, h3]
  norm_num

/-- `K = 2` com uma largura zero: `Z` em `[-50, 50]`, larguras 20 e 80; `p = 1/2`,
`E[Z⁺] = 245/24`, nota `191/240`. -/
theorem ex2_valores : ex2.p exx = 1 / 2 ∧ ex2.EZpos exx = 245 / 24 ∧ ex2.eta exx = 191 / 240 := by
  have h := ex2.completo_dois exx exx_nonneg (k := 0) (l := 1) (by decide) ex2_incertos
    (L := -50) (S := 50) (r := 20) (s := 80)
    (by norm_num [Restricao.infZ, ex2, exx, Fin.sum_univ_two])
    (by norm_num [Restricao.supZ, ex2, exx, Fin.sum_univ_two])
    (by norm_num [larg_dois_coef, ex2, exx])
    (by norm_num [larg_dois_coef, ex2, exx])
  obtain ⟨-, h1, h2, h3⟩ := h
  rw [h1, h2, h3]
  norm_num

/-- Nenhuma incerteza (`K = 0`): `a = (-3, -1)`, `b = -300`; `Z = 50` sempre. -/
def ex0 : Restricao 2 where
  lo := ![-3, -1]
  hi := ![-3, -1]
  bLo := -300
  bHi := -300
  lo_le_hi _ := le_rfl
  bLo_le_bHi := le_rfl

/-- `K = 0`: a fórmula fechada continua valendo e dá `E[Z⁺] = 50` e nota `0`. -/
theorem ex0_valores : ex0.incertos exx = ∅ ∧ ex0.EZpos exx = 50 ∧ ex0.eta exx = 0 := by
  have h : ex0.incertos exx = ∅ := by
    ext i
    simp only [Restricao.incertos, mem_ativos]
    fin_cases i <;> norm_num [larg_dois_coef, ex0, exx]
  have hS : ex0.supZ exx = 50 := by norm_num [Restricao.supZ, ex0, exx, Fin.sum_univ_two]
  refine ⟨h, ?_, ?_⟩
  · rw [ex0.EZpos_fechada, h, hS]; norm_num [formaIH]
  · rw [ex0.eta_fechada, h, Restricao.beta, hS]; norm_num [formaIH]

/-- As hipóteses de `eta_fechada_artigo`, `etaOrig_fechada`, `F_fechada` e `p_fechada` valem em
`ex2`, e a definição original dá o mesmo número. -/
theorem ex2_hipoteses : (∀ i, 0 ≤ exx i) ∧ 0 < ex2.beta exx ∧ (ex2.incertos exx).Nonempty ∧
    ex2.etaOrig exx = 191 / 240 := by
  refine ⟨exx_nonneg, ?_, by simp [ex2_incertos], ?_⟩
  · norm_num [Restricao.beta, Restricao.supZ, ex2, exx, Fin.sum_univ_two]
  · rw [ex2.etaOrig_eq_eta exx_nonneg, ex2_valores.2.2]

/-- Nota ponderada com pesos `1/2` e `1/2`: `371/480`. -/
example (w : Pesos 2) (hw : w.peso = ![1 / 2, 1 / 2]) : etaPond w ![ex1, ex2] exx = 371 / 480 := by
  simp [etaPond, hw, Fin.sum_univ_two, ex1_valores.2.2, ex2_valores.2.2]
  norm_num

/-- Os pesos do exemplo existem. -/
example : ∃ w : Pesos 2, w.peso = ![1 / 2, 1 / 2] :=
  ⟨⟨![1 / 2, 1 / 2], fun j => by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, rfl⟩

end Hardness
