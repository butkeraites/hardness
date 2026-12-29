/-
# Continuidade da nota nos dados

Fonte: `docs/Study_of_hardness/main.tex`, Proposição `prop:continuity`.

O ponto `θ = (lo, hi, bLo, bHi, x)` varia no espaço euclidiano; `Validos` são os que formam uma
restrição com `x ≥ 0`. As funções `…d` são as de `Defs.lean` escritas em `θ` (`etad_dados` etc.).
-/
import Hardness.AxiomasRestricao
import Hardness.CotaInferior
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology

namespace Hardness

/-- `(lo, hi, bLo, bHi, x)`. -/
abbrev Dados (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ × (Fin n → ℝ)

section

variable {n : ℕ}

/-- Os dados que formam uma restrição, com `x ≥ 0`. -/
def Validos (n : ℕ) : Set (Dados n) :=
  {θ | (∀ i, θ.1 i ≤ θ.2.1 i) ∧ θ.2.2.1 ≤ θ.2.2.2.1 ∧ ∀ i, 0 ≤ θ.2.2.2.2 i}

def Zd (θ : Dados n) (u : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, (θ.1 i + (θ.2.1 i - θ.1 i) * u i.succ) * θ.2.2.2.2 i
    - (θ.2.2.1 + (θ.2.2.2.1 - θ.2.2.1) * u 0)

noncomputable def betad (θ : Dados n) : ℝ := max (∑ i, θ.2.1 i * θ.2.2.2.2 i - θ.2.2.1) 0

noncomputable def EZd (θ : Dados n) : ℝ := ∫ u, max (Zd θ u) 0 ∂cubo (n + 1)

noncomputable def etad (θ : Dados n) : ℝ := if 0 < betad θ then 1 - EZd θ / betad θ else 1

/-- Os dados de uma restrição e de um ponto. -/
def dados (c : Restricao n) (x : Fin n → ℝ) : Dados n := (c.lo, c.hi, c.bLo, c.bHi, x)

theorem Zd_dados (c : Restricao n) (x : Fin n → ℝ) : Zd (dados c x) = c.Z x := rfl
theorem betad_dados (c : Restricao n) (x : Fin n → ℝ) : betad (dados c x) = c.beta x := rfl
theorem EZd_dados (c : Restricao n) (x : Fin n → ℝ) : EZd (dados c x) = c.EZpos x := rfl
theorem etad_dados (c : Restricao n) (x : Fin n → ℝ) : etad (dados c x) = c.eta x := rfl

/-- Todo ponto válido vem de uma restrição com `x ≥ 0`. -/
theorem exists_dados {θ : Dados n} (h : θ ∈ Validos n) :
    ∃ (c : Restricao n) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) ∧ dados c x = θ :=
  ⟨⟨θ.1, θ.2.1, θ.2.2.1, θ.2.2.2.1, h.1, h.2.1⟩, θ.2.2.2.2, h.2.2, rfl⟩

theorem dados_validos (c : Restricao n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    dados c x ∈ Validos n := ⟨c.lo_le_hi, c.bLo_le_bHi, hx⟩

theorem continuous_Zd : Continuous fun q : Dados n × (Fin (n + 1) → ℝ) => Zd q.1 q.2 := by
  unfold Zd; fun_prop

/-- **O pior caso é contínuo nos dados**, em todo o espaço. `prop:continuity`, parte (i). -/
theorem continuous_betad : Continuous (betad (n := n)) := by
  unfold betad; fun_prop

/-- **A violação média é contínua nos dados**, em todo o espaço. `prop:continuity`, parte (i). -/
theorem continuous_EZd : Continuous (EZd (n := n)) := by
  unfold EZd
  simp only [cubo_eq_restrict]
  refine continuous_parametric_integral_of_continuous (f := fun θ u => max (Zd θ u) 0) ?_
    isCompact_Icc
  exact continuous_Zd.max continuous_const

/-- **A nota é contínua onde `β > 0`.** Caso de uma linha de `prop:continuity`, parte (iii). -/
theorem continuousAt_etad {θ : Dados n} (h : 0 < betad θ) : ContinuousAt etad θ := by
  have h1 : ContinuousAt (fun θ : Dados n => 1 - EZd θ / betad θ) θ :=
    continuousAt_const.sub (continuous_EZd.continuousAt.div continuous_betad.continuousAt h.ne')
  refine h1.congr ?_
  filter_upwards [continuous_betad.continuousAt.eventually (lt_mem_nhds h)] with θ' h'
  simp [etad, h']

namespace Restricao

variable (c : Restricao n) {x : Fin n → ℝ}

/-- Sob incerteza genuína a lei de `Z` não tem massa em ponto nenhum. -/
theorem sem_atomo (hx : ∀ i, 0 ≤ x i) (hg : c.Genuina x) (t : ℝ) :
    ∀ᵐ u ∂cubo (n + 1), c.Z x u ≠ t := by
  have hK := (c.genuina_iff x hx).1 hg
  let F : ℝ → ℝ := fun s =>
    formaIH (c.larg x) (c.incertos x) (c.incertos x).card (s - c.infZ x)
  have hF : Continuous F := (continuous_formaIH _ _ _).comp (by fun_prop)
  have hle : ∀ s < t, (cubo (n + 1)).real {u | c.Z x u = t} ≤ F t - F s := by
    intro s hs
    have hm : ∀ r, MeasurableSet {u | c.Z x u ≤ r} := fun r =>
      measurableSet_le (c.continuous_Z x).measurable measurable_const
    have h1 : F t - F s = (cubo (n + 1)).real ({u | c.Z x u ≤ t} \ {u | c.Z x u ≤ s}) := by
      have hsub : {u | c.Z x u ≤ s} ⊆ {u | c.Z x u ≤ t} := fun u hu => le_trans hu hs.le
      rw [measureReal_sdiff hsub (hm s),
        c.F_fechada x hx hK, c.F_fechada x hx hK]
    rw [h1]
    refine measureReal_mono fun u hu => ?_
    have hu : c.Z x u = t := hu
    exact ⟨hu.le, fun h => absurd (hu ▸ h : t ≤ s) (not_le.2 hs)⟩
  have hlim : Tendsto (fun s => F t - F s) (𝓝[<] t) (𝓝 0) := by
    have h1 : Tendsto F (𝓝[<] t) (𝓝 (F t)) := (hF.tendsto t).mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_const_nhds (x := F t)).sub h1
    rwa [sub_self] at h2
  have h0 : (cubo (n + 1)).real {u | c.Z x u = t} ≤ 0 :=
    ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with s hs using hle s hs)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)

theorem genuina_of_lt (hx : ∀ i, 0 ≤ x i) (h : c.infZ x < c.supZ x) : c.Genuina x := by
  rw [c.genuina_iff x hx, ← Finset.ne_empty_iff_nonempty]
  intro hK
  have hK' : ativos (c.larg x) = ∅ := hK
  rw [supZ_eq, ← soma_ativos, hK'] at h
  simp at h

theorem infZ_le_supZ (hx : ∀ i, 0 ≤ x i) : c.infZ x ≤ c.supZ x := by
  rw [supZ_eq]
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => c.larg_nonneg hx k
  linarith

end Restricao

/-- Se `Z < 0` quase certamente em `θ₀`, a chance de `Z > 0` tende a zero quando `θ → θ₀`. -/
theorem chance_tende_a_zero {θ₀ : Dados n} (hneg : ∀ᵐ u ∂cubo (n + 1), Zd θ₀ u < 0) :
    Tendsto (fun θ : Dados n => (cubo (n + 1)).real {u | 0 < Zd θ u}) (𝓝 θ₀) (𝓝 0) := by
  have hm : ∀ θ : Dados n, MeasurableSet {u | 0 < Zd θ u} := fun θ =>
    measurableSet_lt measurable_const (by unfold Zd; fun_prop)
  let G : Dados n → (Fin (n + 1) → ℝ) → ℝ := fun θ => {u | 0 < Zd θ u}.indicator 1
  have h1 : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (G θ) (cubo (n + 1)) :=
    Eventually.of_forall fun θ => (measurable_one.indicator (hm θ)).aestronglyMeasurable
  have h2 : ∀ᶠ θ in 𝓝 θ₀, ∀ᵐ u ∂cubo (n + 1), ‖G θ u‖ ≤ 1 :=
    Eventually.of_forall fun θ => Eventually.of_forall fun u => by
      by_cases h : u ∈ {u | 0 < Zd θ u}
      · rw [show G θ u = 1 from indicator_of_mem h _, norm_one]
      · rw [show G θ u = 0 from indicator_of_notMem h _, norm_zero]; exact zero_le_one
  have h3 : ∀ᵐ u ∂cubo (n + 1), Tendsto (fun θ => G θ u) (𝓝 θ₀) (𝓝 0) := by
    filter_upwards [hneg] with u hu
    have hc : Continuous fun θ : Dados n => Zd θ u := by
      unfold Zd; fun_prop
    have he : ∀ᶠ θ in 𝓝 θ₀, Zd θ u < 0 := (hc.tendsto θ₀).eventually (gt_mem_nhds hu)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with θ hθ
    have h : u ∉ {u | 0 < Zd θ u} := fun h => lt_asymm hθ h
    exact (indicator_of_notMem h _).symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) h1 h2
    (integrable_const _) h3
  have he : ∀ θ, ∫ u, G θ u ∂cubo (n + 1) = (cubo (n + 1)).real {u | 0 < Zd θ u} :=
    fun θ => integral_indicator_one (hm θ)
  simp only [he, integral_zero] at h
  exact h

/-- **A nota é contínua, com valor 1, na fronteira `β = 0`, se `inf Z < 0`.** `prop:continuity`,
parte (ii). Vale para dados
válidos chegando ao ponto por qualquer caminho dentro de `Validos`. -/
theorem continuousWithinAt_fronteira (c : Restricao n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hb : c.beta x = 0) (hL : c.infZ x < 0) :
    etad (dados c x) = 1 ∧ ContinuousWithinAt etad (Validos n) (dados c x) := by
  have h1 : etad (dados c x) = 1 := by rw [etad_dados, c.eta_eq_one_iff hx, hb]
  refine ⟨h1, ?_⟩
  -- quase certamente `Z < 0` no ponto limite
  have hS : c.supZ x ≤ 0 := max_eq_right_iff.1 hb
  have hneg : ∀ᵐ u ∂cubo (n + 1), c.Z x u < 0 := by
    rcases hS.lt_or_eq with h | h
    · filter_upwards [ae_mem_cubo] with u hu using (c.Z_le_supZ hx hu).trans_lt h
    · filter_upwards [ae_mem_cubo, c.sem_atomo hx (c.genuina_of_lt hx (h ▸ hL)) 0] with u hu h0
      exact lt_of_le_of_ne ((c.Z_le_supZ hx hu).trans hS) h0
  -- logo a chance de falha tende a zero
  let q : Dados n → ℝ := fun θ => (cubo (n + 1)).real {u | 0 < Zd θ u}
  have hq : Tendsto q (𝓝 (dados c x)) (𝓝 0) := chance_tende_a_zero hneg
  have hqp : ∀ θ ∈ Validos n, 1 - q θ ≤ etad θ ∧ etad θ ≤ 1 := by
    intro θ hθ
    obtain ⟨c', x', hx', rfl⟩ := exists_dados hθ
    have h2 := c'.p_ge_one_sub_eta hx'
    have h3 : q (dados c' x') = c'.p x' := rfl
    rw [h3, etad_dados]
    exact ⟨by linarith, (c'.eta_mem_Icc hx').2⟩
  rw [ContinuousWithinAt, h1]
  have hlow : Tendsto (fun θ => 1 - q θ) (𝓝[Validos n] (dados c x)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hq.mono_left nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ using (hqp θ hθ).1
  · filter_upwards [self_mem_nhdsWithin] with θ hθ using (hqp θ hθ).2

/-- **Onde `Z ≡ 0` a nota é descontínua**: ali ela vale 1, e baixar o lado direito de `ε > 0` a leva
a 0. `prop:continuity`, parte (ii). -/
theorem descontinua_em_zero (c : Restricao n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h0 : ∀ u, c.Z x u = 0) : ¬ ContinuousWithinAt etad (Validos n) (dados c x) := by
  intro hcont
  have hS : c.supZ x = 0 := by rw [← c.Z_canto x, h0]
  have hng : ¬ c.Genuina x := by
    intro hg
    have h1 : ∀ᵐ u ∂cubo (n + 1), False :=
      (c.sem_atomo hx hg 0).mono fun u hu => hu (h0 u)
    rw [ae_iff] at h1
    simp at h1
  let c' : ℝ → Restricao n := fun ε =>
    ⟨c.lo, c.hi, c.bLo - ε, c.bHi - ε, c.lo_le_hi, sub_le_sub_right c.bLo_le_bHi ε⟩
  have heta : ∀ ε > 0, etad (dados (c' ε) x) = 0 := by
    intro ε hε
    have hs : (c' ε).supZ x = ε := by
      have : (c' ε).supZ x = c.supZ x + ε := by simp only [Restricao.supZ, c']; ring
      rw [this, hS, zero_add]
    refine (c' ε).eta_eq_zero x hx ?_ ?_
    · rintro (h | h)
      · exact hng (Or.inl h)
      · refine hng (Or.inr ?_)
        have h : 0 < (c.bHi - ε) - (c.bLo - ε) := h
        linarith
    · rw [Restricao.beta, hs, max_eq_left hε.le]; exact hε
  have hpath : Tendsto (fun ε => dados (c' ε) x) (𝓝[>] 0) (𝓝[Validos n] (dados c x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun ε => dados_validos _ hx⟩
    have hc : Continuous fun ε : ℝ => (c.lo, c.hi, c.bLo - ε, c.bHi - ε, x) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : etad (dados c x) = 1 := by
    rw [etad_dados, c.eta_eq_one_iff hx, Restricao.beta, hS, max_self]
  have h2 := hcont.tendsto.comp hpath
  rw [h1] at h2
  have h3 : Tendsto (etad ∘ fun ε => dados (c' ε) x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε using (heta ε hε).symm)
  exact one_ne_zero (tendsto_nhds_unique h2 h3)

/-- **Proposição da continuidade, inteira**: num ponto com `x ≥ 0`, a nota de uma restrição é
contínua nos dados e em `x` se e só se `Z` não é identicamente zero ali. `prop:continuity`,
parte (ii). -/
theorem continua_iff (c : Restricao n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ContinuousWithinAt etad (Validos n) (dados c x) ↔ ¬ ∀ u, c.Z x u = 0 := by
  constructor
  · exact fun h h0 => descontinua_em_zero c hx h0 h
  · intro h
    rcases (c.beta_nonneg x).lt_or_eq with hb | hb
    · exact (continuousAt_etad (θ := dados c x) hb).continuousWithinAt
    · refine (continuousWithinAt_fronteira c hx hb.symm ?_).2
      have hS : c.supZ x ≤ 0 := max_eq_right_iff.1 hb.symm
      refine lt_of_le_of_ne ((c.infZ_le_supZ hx).trans hS) fun hL => h fun u => ?_
      have hS0 : c.supZ x = 0 := le_antisymm hS (hL ▸ c.infZ_le_supZ hx)
      have hK : c.incertos x = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hK
        obtain ⟨k, hk⟩ := hK
        have := Finset.sum_pos' (s := Finset.univ) (fun j _ => c.larg_nonneg hx j)
          ⟨k, Finset.mem_univ _, c.larg_pos x hx hk⟩
        have h2 := c.supZ_eq x
        linarith
      rw [c.Z_sem_incerteza x hK, hS0]

/-- A nota ponderada nos dados de `m` linhas `(lo, hi, bLo, bHi)` e em `x`. -/
noncomputable def etaPondd {m : ℕ} (w : Pesos m)
    (q : (Fin m → (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ j, w.peso j * etad ((q.1 j).1, (q.1 j).2.1, (q.1 j).2.2.1, (q.1 j).2.2.2, q.2)

/-- **A nota ponderada é contínua onde todo `β_j > 0`.** `prop:continuity`, parte (iii). -/
theorem continuousAt_etaPondd {m : ℕ} (w : Pesos m)
    {q : (Fin m → (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ)}
    (h : ∀ j, 0 < betad ((q.1 j).1, (q.1 j).2.1, (q.1 j).2.2.1, (q.1 j).2.2.2, q.2)) :
    ContinuousAt (etaPondd w) q := by
  unfold etaPondd
  refine tendsto_finsetSum _ fun j _ => ?_
  have hc : Continuous fun q : (Fin m → (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) × (Fin n → ℝ) =>
      ((q.1 j).1, (q.1 j).2.1, (q.1 j).2.2.1, (q.1 j).2.2.2, q.2) := by fun_prop
  exact continuousAt_const.mul
    (ContinuousAt.comp (g := etad) (continuousAt_etad (h j)) hc.continuousAt)

/-- Exemplos: em `ex2` a nota é contínua; em `a = 1`, `b = 1`, `x = 1` (`Z ≡ 0`) não é. -/
theorem exemplos_continuidade :
    ContinuousWithinAt etad (Validos 2) (dados ex2 exx) ∧
    ¬ ContinuousWithinAt etad (Validos 1)
      (dados ⟨fun _ => 1, fun _ => 1, 1, 1, fun _ => le_rfl, le_rfl⟩ fun _ => 1) :=
  ⟨(continuousAt_etad (θ := dados ex2 exx) ex2_hipoteses.2.1).continuousWithinAt,
    descontinua_em_zero _ (fun _ => zero_le_one) fun u => by
      simp [Restricao.Z, Restricao.coef, Restricao.rhs]⟩

end

end Hardness
