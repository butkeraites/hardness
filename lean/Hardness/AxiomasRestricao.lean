/-
# A nota de uma restrição é a nota `η(P, β)` da lei de `Z`

Fonte: `docs/Study_of_hardness/main.tex`, Definições `def:refmeasure` e `def:hardness`, Teorema
`thm:axioms`, parte (iv) (o par `(P, β)`), e Proposição `prop:recovery`, partes (ii) e (iii).
-/
import Hardness.AxiomasUnicidade
import Hardness.Basic
import Hardness.Genuina
import Hardness.ClosedFormCasos

open MeasureTheory Set Filter Topology

namespace Hardness.Restricao

variable {n : ℕ} (c : Restricao n) (x : Fin n → ℝ)

/-- O par `(P, β)` de uma restrição: `P` é a lei de `Z` sob o cubo e `β` o pior caso. Só existe para
`β > 0`, que é a condição do domínio `D`; com `β = 0` a nota é 1 por definição. -/
noncomputable def par (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) : Dominio where
  P := ⟨(cubo (n + 1)).map (c.Z x),
    (Measure.isProbabilityMeasure_map_iff (c.continuous_Z x).aemeasurable).2 inferInstance⟩
  beta := c.beta x
  beta_pos := hb
  suporte := by
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : Fin (n + 1) → ℝ)) (b := 1)).bddBelow_image
      (c.continuous_Z x).continuousOn
    refine ⟨m, ?_⟩
    change (cubo (n + 1)).map (c.Z x) _ = 0
    rw [Measure.map_apply (c.continuous_Z x).measurable measurableSet_Icc.compl]
    have h : ∀ᵐ u ∂cubo (n + 1), c.Z x u ∈ Icc m (c.beta x) := by
      filter_upwards [ae_mem_cubo, c.ae_Z_le_beta hx] with u hu hle
      exact ⟨hm ⟨u, ⟨fun i => (hu i).1, fun i => (hu i).2⟩, rfl⟩, hle⟩
    exact h

/-- **A nota de `Defs.lean` é `η(P, β)`**, com `P` a lei de `Z` sob o cubo e `β` o pior caso.
Hipóteses: `x ≥ 0` e `β > 0`, as do artigo. -/
theorem eta_eq_nota (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) : c.eta x = (c.par x hx hb).nota := by
  rw [eta, ite_eq_left hb]
  change _ = 1 - (∫ z, max z 0 ∂(cubo (n + 1)).map (c.Z x)) / c.beta x
  rw [integral_map (c.continuous_Z x).aemeasurable (by fun_prop)]
  rfl

/-- **Todo escore com A1, A3, A4 e continuidade, aplicado à lei de `Z`, dá a nota da restrição**;
a primeira igualdade é com a definição original `∫₀¹ P(Z ≤ αβ) dα`. -/
theorem escore_eq_eta {h : Dominio → ℝ} (h1 : A1 h) (h3 : A3 h) (h4 : A4 h) (hc : ContinuaFraca h)
    (hx : ∀ i, 0 ≤ x i) (hb : 0 < c.beta x) :
    c.etaOrig x = h (c.par x hx hb) ∧ c.eta x = h (c.par x hx hb) := by
  rw [unicidade h1 h3 h4 hc, c.etaOrig_eq_eta hx, c.eta_eq_nota x hx hb]
  exact ⟨rfl, rfl⟩

/-! ## Nota positiva sob incerteza genuína -/

theorem genuina_iff (hx : ∀ i, 0 ≤ x i) : c.Genuina x ↔ (c.incertos x).Nonempty := by
  constructor
  · rintro (⟨i, hi⟩ | h)
    · exact ⟨i.succ, mem_ativos.2 (by simpa [larg] using hi.ne')⟩
    · exact ⟨0, mem_ativos.2 (by simpa [larg] using h.ne')⟩
  · rintro ⟨k, hk⟩
    have hk := c.larg_pos x hx hk
    revert hk
    refine Fin.cases (fun h => Or.inr (by simpa [larg] using h))
      (fun i h => Or.inl ⟨i, by simpa [larg] using h⟩) k

/-- **Nota positiva sob incerteza genuína** (Proposição `prop:recovery`, parte (ii)), por restrição.
-/
theorem eta_pos (hx : ∀ i, 0 ≤ x i) (hg : c.Genuina x) : 0 < c.eta x := by
  unfold eta
  split_ifs with hb
  swap
  · exact one_pos
  rw [sub_pos, div_lt_one hb]
  -- o canto favorável, `b = bHi` e `a = lo`, onde `Z = inf Z < sup Z`
  let u₀ : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => 0
  have hZ : c.Z x u₀ = c.infZ x := by simp [u₀, Z, coef, rhs, infZ]
  have hlt : c.infZ x < c.supZ x := by
    obtain ⟨k, hk⟩ := (c.genuina_iff x hx).1 hg
    rw [supZ_eq]
    have := Finset.sum_pos' (s := Finset.univ) (fun j _ => c.larg_nonneg hx j)
      ⟨k, Finset.mem_univ _, c.larg_pos x hx hk⟩
    linarith
  have hs : c.supZ x ≤ c.beta x := le_max_left _ _
  have hpos := cubo_pos (f := fun u => c.beta x - max (c.Z x u) 0) (by fun_prop) (u₀ := u₀)
    (by intro i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [u₀])
    (by simp only [hZ, sub_pos]; exact max_lt (hlt.trans_le hs) hb)
  have hi : Integrable (fun u => c.beta x - max (c.Z x u) 0) (cubo (n + 1)) :=
    integravel_cubo (by fun_prop)
  have h0 : 0 ≤ᵐ[cubo (n + 1)] fun u => c.beta x - max (c.Z x u) 0 := by
    filter_upwards [c.ae_Z_le_beta hx] with u hu
    exact sub_nonneg.2 (max_le hu hb.le)
  have hI : 0 < ∫ u, (c.beta x - max (c.Z x u) 0) ∂cubo (n + 1) := by
    rw [integral_pos_iff_support_of_nonneg_ae h0 hi]
    exact hpos.trans_le (measure_mono fun u hu => ne_of_gt hu)
  rw [integral_sub (integrable_const _) (c.integravel_Zpos x)] at hI
  simpa [EZpos] using hI

/-- Sem incerteza genuína e com `β > 0`, a nota é `0`: a hipótese é necessária. -/
theorem eta_eq_zero (hx : ∀ i, 0 ≤ x i) (hg : ¬ c.Genuina x) (hb : 0 < c.beta x) :
    c.eta x = 0 := by
  have hK : c.incertos x = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty, ← c.genuina_iff x hx]; exact hg
  have hS : 0 < c.supZ x := (lt_max_iff.1 hb).resolve_right (lt_irrefl _)
  rw [eta, ite_eq_left hb, EZpos]
  simp only [c.Z_sem_incerteza x hK]
  simp [beta, max_eq_left hS.le, hS.ne']

end Hardness.Restricao

namespace Hardness

/-- **Nota ponderada positiva** se alguma restrição tem incerteza genuína: basta uma
(`prop:recovery`, parte (ii)). -/
theorem etaPond_pos_de_uma {m n : ℕ} (w : Pesos m) (cs : Fin m → Restricao n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (j : Fin m) (hg : (cs j).Genuina x) : 0 < etaPond w cs x :=
  Finset.sum_pos' (fun k _ => mul_nonneg (w.pos k).le ((cs k).eta_mem_Icc hx).1)
    ⟨j, Finset.mem_univ _, mul_pos (w.pos j) ((cs j).eta_pos x hx hg)⟩

/-- Uma variável, `a ∈ [M, M+1]`, `b = 0`. -/
def larguraUm (M : ℝ) : Restricao 1 where
  lo := fun _ => M
  hi := fun _ => M + 1
  bLo := 0
  bHi := 0
  lo_le_hi _ := by linarith
  bLo_le_bHi := le_rfl

theorem larguraUm_genuina (M : ℝ) : (larguraUm M).Genuina fun _ => 1 :=
  Or.inl ⟨0, by simp [larguraUm]⟩

theorem eta_larguraUm {M : ℝ} (hM : 0 ≤ M) : (larguraUm M).eta (fun _ => 1) = 1 / (2 * (M + 1)) := by
  have h1 : (larguraUm M).incertos (fun _ => 1) = {1} := by
    ext i
    simp only [Restricao.incertos, mem_ativos]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Restricao.larg, larguraUm]
    · have : i.succ = (1 : Fin 2) := by rw [Subsingleton.elim i 0]; rfl
      rw [this]
      simp only [Finset.mem_singleton, iff_true]
      change (M + 1 - M) * 1 ≠ 0
      norm_num
  have h := ((larguraUm M).completo_um (fun _ => 1) (fun _ => zero_le_one) h1 (L := M) (r := 1)
    (by simp [Restricao.infZ, larguraUm]) (by
      change (1 : ℝ) = (M + 1 - M) * 1
      ring)).2.2.2
  rw [h, ite_eq_left hM]

/-- **O ínfimo é 0 e não é atingido**: sob incerteza genuína a nota é sempre
positiva, e fica abaixo de qualquer `ε > 0`. Exemplo: `Z` uniforme em `[M, M+1]`. -/
theorem infimo_zero : (∀ (c : Restricao 1) (x : Fin 1 → ℝ), (∀ i, 0 ≤ x i) → c.Genuina x →
      0 < c.eta x) ∧
    ∀ ε > 0, ∃ (c : Restricao 1) (x : Fin 1 → ℝ), (∀ i, 0 ≤ x i) ∧ c.Genuina x ∧ c.eta x < ε := by
  refine ⟨fun c x hx hg => c.eta_pos x hx hg, fun ε hε => ⟨larguraUm (1 / ε), fun _ => 1,
    fun _ => zero_le_one, larguraUm_genuina _, ?_⟩⟩
  have h : 0 < 1 / ε := by positivity
  rw [eta_larguraUm h.le, div_lt_iff₀ (by positivity)]
  have : ε * (1 / ε) = 1 := by field_simp
  nlinarith

/-- Exemplo: em `ex2` (dois termos incertos) o par `(P, β)` existe e a nota `η(P, β)` é `191/240`.
-/
theorem ex2_par : ∃ hb : 0 < ex2.beta exx, (ex2.par exx exx_nonneg hb).nota = 191 / 240 :=
  ⟨ex2_hipoteses.2.1, by rw [← Restricao.eta_eq_nota, ex2_valores.2.2]⟩

end Hardness
