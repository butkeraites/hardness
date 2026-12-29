/-
# A fórmula fechada da nota

Fonte: `docs/Study_of_hardness/main.tex`, eq. `cdf_irwinhall` (Irwin–Hall com larguras `r_k > 0`) e
eq. `eq:intF` (integral e nota), e `docs/Study_of_hardness/proofs/06-irwin-hall.md`.

* `irwin_hall`, `irwin_hall_media`, `irwin_hall_integral`: a soma `L + Σ r_k V_k`, `K` qualquer;
* `Restricao.*_fechada*`: a violação `Z` de uma restrição, com as larguras zero tratadas;
* `uma_*`, `duas_*`: os casos `K = 1` e `K = 2` por extenso, em `Hardness/ClosedFormCasos.lean`.

Os cálculos estão em `Hardness/ClosedFormIH.lean`. Lá, `ativos r` são os índices com `r i ≠ 0` e
`formaIH r A q t = (1 / (q! ∏_{i∈A} r_i)) Σ_{S⊆A} (-1)^|S| [t - Σ_{i∈S} r_i]₊^q`.
-/
import Hardness.ClosedFormIH
import Hardness.Lei
import Hardness.InfZ

open MeasureTheory Set

namespace Hardness

/-! ## `K` geral: soma de uniformes de larguras positivas -/

theorem formaIH_univ {K : ℕ} (r : Fin K → ℝ) (q : ℕ) (t : ℝ) :
    formaIH r Finset.univ q t =
      1 / (q.factorial * ∏ k, r k) *
        ∑ J : Finset (Fin K), (-1) ^ J.card * max (t - ∑ k ∈ J, r k) 0 ^ q := by
  rw [formaIH, numIH, Finset.powerset_univ, one_div_mul_eq_div]

/-- **Distribuição de Irwin–Hall com larguras quaisquer** (eq. `cdf_irwinhall`;
proofs/06, item (i)). `V_1, …, V_K` independentes e uniformes em `[0,1]` (`cubo K`), `r_k > 0`:
`P(L + Σ r_k V_k ≤ t) = 1/(K! ∏ r_k) Σ_J (-1)^|J| [t - L - Σ_{k∈J} r_k]₊^K`, para todo `t` real.

A hipótese `K ≥ 1` é necessária: com `K = 0` a fórmula é falsa para `t < L`: veja
`irwin_hall_falha_em_zero`. -/
theorem irwin_hall {K : ℕ} (hK : 1 ≤ K) (r : Fin K → ℝ) (hr : ∀ k, 0 < r k) (L t : ℝ) :
    (cubo K).real {v | L + ∑ k, r k * v k ≤ t} =
      1 / (K.factorial * ∏ k, r k) *
        ∑ J : Finset (Fin K), (-1) ^ J.card * max (t - L - ∑ k ∈ J, r k) 0 ^ K := by
  have hA : ativos r = Finset.univ := ativos_eq_univ fun k => (hr k).ne'
  have h := prob_soma_le r (fun k => (hr k).le) (by rw [hA]; exact ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
    (t - L)
  rw [hA, Finset.card_univ, Fintype.card_fin, formaIH_univ] at h
  rw [← h]
  congr 1
  ext v
  simp [le_sub_iff_add_le']

/-- Com `K = 0` a fórmula dá 1 e a probabilidade é 0 (`L = 0`, `t = -1`). -/
theorem irwin_hall_falha_em_zero (r : Fin 0 → ℝ) :
    (cubo 0).real {v | (0 : ℝ) + ∑ k, r k * v k ≤ -1} ≠
      1 / ((0).factorial * ∏ k, r k) *
        ∑ J : Finset (Fin 0), (-1) ^ J.card * max ((-1 : ℝ) - 0 - ∑ k ∈ J, r k) 0 ^ 0 := by
  have h : {v : Fin 0 → ℝ | (0 : ℝ) + ∑ k, r k * v k ≤ -1} = ∅ := by
    ext v; simp
  rw [h]
  simp only [measureReal_empty, Fintype.sum_unique]
  simp
  exact (pow_ne_zero _ (by norm_num)).symm

/-- **Média da parte positiva** para `K` qualquer (inclusive `K = 0`), `r_k > 0`:
`E[(t - Σ r_k V_k)₊] = 1/((K+1)! ∏ r_k) Σ_J (-1)^|J| [t - Σ_{k∈J} r_k]₊^(K+1)`.
Equivale a `eq:intF` e é a forma que a indução usa. -/
theorem irwin_hall_media {K : ℕ} (r : Fin K → ℝ) (hr : ∀ k, 0 < r k) (t : ℝ) :
    ∫ v, max (t - ∑ k, r k * v k) 0 ∂cubo K =
      1 / ((K + 1).factorial * ∏ k, r k) *
        ∑ J : Finset (Fin K), (-1) ^ J.card * max (t - ∑ k ∈ J, r k) 0 ^ (K + 1) := by
  rw [media_partePos, ativos_eq_univ fun k => (hr k).ne', Finset.card_univ, Fintype.card_fin,
    formaIH_univ]

/-- **Integral da distribuição** (eq. `eq:intF`; proofs/06, item (ii)):
`∫₀ᵀ F = 1/(K! R (K+1)) Σ_J (-1)^|J| ([T - τ_J]₊^(K+1) - [-τ_J]₊^(K+1))`, `τ_J = L + Σ_{k∈J} r_k`,
`R = ∏ r_k`. Vale para todo `T` real. A hipótese `K ≥ 1` vem da prova, que integra `irwin_hall`: ao
contrário da distribuição, esta fórmula também é verdadeira com `K = 0`, o que não está provado
aqui. O caso sem termo incerto que interessa à nota está em `Restricao.etaOrig_fechada`. -/
theorem irwin_hall_integral {K : ℕ} (hK : 1 ≤ K) (r : Fin K → ℝ) (hr : ∀ k, 0 < r k) (L T : ℝ) :
    ∫ t in (0 : ℝ)..T, (cubo K).real {v | L + ∑ k, r k * v k ≤ t} =
      1 / (K.factorial * (∏ k, r k) * (K + 1)) *
        ∑ J : Finset (Fin K), (-1) ^ J.card *
          (max (T - (L + ∑ k ∈ J, r k)) 0 ^ (K + 1) - max (-(L + ∑ k ∈ J, r k)) 0 ^ (K + 1)) := by
  have h : ∀ t, (cubo K).real {v | L + ∑ k, r k * v k ≤ t} = formaIH r Finset.univ K (t - L) := by
    intro t; rw [irwin_hall hK r hr, formaIH_univ]
  simp only [h]
  rw [intervalIntegral.integral_comp_sub_right (fun s => formaIH r Finset.univ K s) L,
    integral_formaIH r _ hK, formaIH_univ, formaIH_univ, ← mul_sub, ← Finset.sum_sub_distrib,
    Nat.factorial_succ]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun J _ => ?_
    rw [← mul_sub, sub_sub, zero_sub, ← neg_add']

/-! ## A violação de uma restrição -/

namespace Restricao

variable {n : ℕ} (c : Restricao n) (x : Fin n → ℝ)

theorem supZ_eq : c.supZ x = c.infZ x + ∑ k, c.larg x k := by
  simp only [supZ, infZ, larg, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_mul,
    Finset.sum_sub_distrib]
  ring

theorem soma_ativos (r : Fin n → ℝ) : ∑ k ∈ ativos r, r k = ∑ k, r k :=
  Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
    by_contra h; exact hk (mem_ativos.2 h)

/-- Os termos incertos da restrição: os de largura não nula. `(incertos).card` é o `K_j` do artigo.
-/
noncomputable def incertos : Finset (Fin (n + 1)) := ativos (c.larg x)

/-- `P(Z ≤ t) = P(L + Σ larg_k V_k ≤ t)`. -/
theorem F_reduzida (t : ℝ) :
    (cubo (n + 1)).real {u | c.Z x u ≤ t} =
      (cubo (n + 1)).real {v | ∑ k, c.larg x k * v k ≤ t - c.infZ x} := by
  have h1 : MeasurePreserving (fun t : ℝ => 1 - t) ((volume : Measure ℝ).restrict (Icc 0 1))
      ((volume : Measure ℝ).restrict (Icc 0 1)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    simpa using this
  have h : MeasurePreserving (fun (u : Fin (n + 1) → ℝ) k => 1 - u k) (cubo (n + 1))
      (cubo (n + 1)) := measurePreserving_pi _ _ fun _ => h1
  have h2 := (h.comp (reflete_preserva n)).measureReal_preimage
    (s := {v | ∑ k, c.larg x k * v k ≤ t - c.infZ x})
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
  rw [← h2]
  congr 1
  ext u
  simp only [mem_ofPred_eq, mem_preimage, Function.comp, c.Z_eq x u, c.supZ_eq x, mul_sub, mul_one,
    Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- **Distribuição da violação** (eq. `cdf_irwinhall`), com larguras zero
permitidas: a soma corre só nos subconjuntos dos termos incertos. Hipóteses: `x ≥ 0`, como no
artigo, e pelo menos um termo incerto (`K ≥ 1`); sem termo incerto, veja `F_sem_incerteza`. -/
theorem F_fechada (hx : ∀ i, 0 ≤ x i) (hK : (c.incertos x).Nonempty) (t : ℝ) :
    (cubo (n + 1)).real {u | c.Z x u ≤ t} =
      formaIH (c.larg x) (c.incertos x) (c.incertos x).card (t - c.infZ x) := by
  rw [F_reduzida, prob_soma_le _ (c.larg_nonneg hx) hK, incertos]

theorem Z_sem_incerteza (hK : c.incertos x = ∅) (u) : c.Z x u = c.supZ x := by
  have h : ∀ k, c.larg x k = 0 := by
    intro k
    by_contra h
    have : k ∈ c.incertos x := mem_ativos.2 h
    simp [hK] at this
  simp [c.Z_eq x u, h]

/-- Sem termo incerto, `Z` é constante e a distribuição é um degrau. -/
theorem F_sem_incerteza (hK : c.incertos x = ∅) (t : ℝ) :
    (cubo (n + 1)).real {u | c.Z x u ≤ t} = if c.supZ x ≤ t then 1 else 0 := by
  simp only [c.Z_sem_incerteza x hK]
  split_ifs with h <;> simp [h]

/-- Sem termo incerto, a chance de falha é 0 ou 1. -/
theorem p_sem_incerteza (hK : c.incertos x = ∅) : c.p x = if 0 < c.supZ x then 1 else 0 := by
  simp only [p, c.Z_sem_incerteza x hK]
  split_ifs with h <;> simp [h]

/-- **Violação média em forma fechada**: `E[Z⁺] = 1/((K+1)! ∏ r_k) Σ_J (-1)^|J| [S - r_J]₊^(K+1)`,
com `S = supZ` e `J` nos termos incertos. Uma soma só, para todo `x`, com qualquer número de
larguras zero, até todas. Só para `x ≥ 0` é certo que `supZ` é o supremo de `Z` e que as larguras
são positivas; fora disso é uma igualdade algébrica. Equivale à combinação da
eq. `eq:intF` com `E[Z⁺] = β - ∫₀^β F`. -/
theorem EZpos_fechada :
    c.EZpos x = formaIH (c.larg x) (c.incertos x) ((c.incertos x).card + 1) (c.supZ x) := by
  rw [EZpos_reduzida, media_partePos, incertos]

/-- **Chance de falha em forma fechada**, `p = 1 - F_Z(0)`. -/
theorem p_fechada (hx : ∀ i, 0 ≤ x i) (hK : (c.incertos x).Nonempty) :
    c.p x = 1 - formaIH (c.larg x) (c.incertos x) (c.incertos x).card (-c.infZ x) := by
  have h := c.F_fechada x hx hK 0
  rw [zero_sub] at h
  have hm : MeasurableSet {u | c.Z x u ≤ 0} :=
    measurableSet_le (c.continuous_Z x).measurable measurable_const
  have h1 := probReal_add_probReal_compl (μ := cubo (n + 1)) hm
  have h2 : {u | c.Z x u ≤ 0}ᶜ = {u | 0 < c.Z x u} := by ext u; simp
  rw [h2] at h1
  rw [p, ← h]
  linarith

/-- **A nota de uma restrição pela fórmula fechada, uma soma só.** Vale para todo `x` e para
qualquer número de larguras zero. Mas `eta` só é a nota do artigo quando `x ≥ 0`: com `a ∈ [-1, 0]`,
`b = 0` e `x = -1`, `Z` é uniforme em `[0, 1]` e `supZ = 0`, logo `eta = 1`, enquanto a nota com o
máximo verdadeiro seria `1/2`. A definição `eta` é a de `Hardness/Defs.lean`. Artigo: o que se segue
da eq. `eq:intF`, com `E[Z⁺]` no lugar de `∫F`. -/
theorem eta_fechada :
    c.eta x = if 0 < c.beta x then
      1 - formaIH (c.larg x) (c.incertos x) ((c.incertos x).card + 1) (c.supZ x) / c.beta x
      else 1 := by
  rw [eta, EZpos_fechada]

/-- **A definição original pela fórmula fechada, exatamente como no artigo**: se `x ≥ 0` e `β > 0`,
`∫₀¹ P(Z ≤ αβ) dα = (1/β) · 1/((K+1)! R) Σ_J (-1)^|J| ([β - τ_J]₊^(K+1) - [-τ_J]₊^(K+1))`,
`τ_J = L + r_J`, `J` nos termos incertos, `R` o produto das larguras deles. Vale inclusive sem termo
incerto (`K = 0`), embora a fórmula de `F` não valha. -/
theorem etaOrig_fechada (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) :
    c.etaOrig x =
      1 / c.beta x *
        (1 / (((c.incertos x).card + 1).factorial * ∏ k ∈ c.incertos x, c.larg x k) *
          ∑ J ∈ (c.incertos x).powerset, (-1) ^ J.card *
            (max (c.beta x - (c.infZ x + ∑ k ∈ J, c.larg x k)) 0 ^ ((c.incertos x).card + 1) -
              max (-(c.infZ x + ∑ k ∈ J, c.larg x k)) 0 ^ ((c.incertos x).card + 1))) := by
  have key : c.etaOrig x = 1 / c.beta x *
      (formaIH (c.larg x) (c.incertos x) ((c.incertos x).card + 1) (c.beta x - c.infZ x) -
        formaIH (c.larg x) (c.incertos x) ((c.incertos x).card + 1) (0 - c.infZ x)) := by
    rcases (c.incertos x).eq_empty_or_nonempty with hK | hK
    · have hS : 0 < c.supZ x := by
        by_contra h
        rw [beta, max_eq_right (not_lt.1 h)] at hb
        exact lt_irrefl _ hb
      have hB : c.beta x = c.supZ x := max_eq_left hS.le
      have hL : c.infZ x = c.supZ x := by
        rw [supZ_eq, ← soma_ativos]
        have : ativos (c.larg x) = ∅ := hK
        simp [this]
      rw [c.etaOrig_eq_eta hx, eta_fechada, ite_eq_left hb, hK, hL, hB]
      simp [formaIH, hS.le, hS.ne']
    · rw [← integral_formaIH _ _ (Finset.card_pos.2 hK),
        ← intervalIntegral.integral_comp_sub_right (fun s => formaIH _ _ _ s) (c.infZ x), etaOrig]
      have h2 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
        (fun t => (cubo (n + 1)).real {u | c.Z x u ≤ t}) hb.ne'
      simp only [zero_mul, one_mul, smul_eq_mul] at h2
      rw [h2, one_div]
      simp only [c.F_fechada x hx hK]
  rw [key, formaIH, formaIH, numIH, numIH, ← sub_div, ← Finset.sum_sub_distrib,
    one_div_mul_eq_div (_ * _)]
  congr 2
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← mul_sub, sub_sub, zero_sub, ← neg_add']

/-- **A nota pela fórmula do artigo**: o mesmo que `etaOrig_fechada`, para
`eta`. -/
theorem eta_fechada_artigo (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) :
    c.eta x =
      1 / c.beta x *
        (1 / (((c.incertos x).card + 1).factorial * ∏ k ∈ c.incertos x, c.larg x k) *
          ∑ J ∈ (c.incertos x).powerset, (-1) ^ J.card *
            (max (c.beta x - (c.infZ x + ∑ k ∈ J, c.larg x k)) 0 ^ ((c.incertos x).card + 1) -
              max (-(c.infZ x + ∑ k ∈ J, c.larg x k)) 0 ^ ((c.incertos x).card + 1))) := by
  rw [← c.etaOrig_eq_eta hx, c.etaOrig_fechada x hx hb]

end Restricao

/-- **A nota ponderada pela fórmula fechada**. Como em `Restricao.eta_fechada`, a
igualdade vale para todo `x`, e é a nota do artigo quando `x ≥ 0`. -/
theorem etaPond_fechada {m n : ℕ} (w : Pesos m) (cs : Fin m → Restricao n) (x : Fin n → ℝ) :
    etaPond w cs x = ∑ j, w.peso j * if 0 < (cs j).beta x then
      1 - formaIH ((cs j).larg x) ((cs j).incertos x) (((cs j).incertos x).card + 1)
        ((cs j).supZ x) / (cs j).beta x else 1 := by
  simp only [etaPond, Restricao.eta_fechada]

end Hardness
