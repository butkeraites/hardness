/-
# A contraparte robusta com meta de nota

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`,
Definição `def:opt-rc` e Teorema `thm:opt-rc`, partes (i) e (ii): minimizar `v·x` em `X` com
`η_j(x) ≥ τ_j`. Aqui `X` é qualquer conjunto, e `x ≥ 0` entra na região viável. Os
cortes, parte (iii), estão em `ConvexCorte.lean`, e as condições de ótimo, em `ConvexKKT.lean`.
-/
import Hardness.Convex
import Mathlib.Topology.Instances.EReal.Lemmas

open Set Filter Topology

namespace Hardness

variable {m n : ℕ} (cs : Fin m → Restricao n) (X : Set (Fin n → ℝ)) (v : Fin n → ℝ)

/-- Região viável de `RC(τ)`. -/
def viavelRC (τ : Fin m → ℝ) : Set (Fin n → ℝ) := X ∩ superNivelTodas cs τ

/-- Custo ótimo `c*(τ)`: ínfimo de `v·x` na região viável, `+∞` se ela é vazia. -/
noncomputable def custoRC (τ : Fin m → ℝ) : EReal :=
  ⨅ x ∈ viavelRC cs X τ, ((∑ i, v i * x i : ℝ) : EReal)

/-- **`RC(τ)` tem região viável convexa** se `X` é convexo (parte (i)). -/
theorem convex_viavelRC (hX : Convex ℝ X) (τ : Fin m → ℝ) : Convex ℝ (viavelRC cs X τ) :=
  hX.inter (convex_superNivelTodas cs τ)

/-- **Metas maiores encolhem a região viável** (parte (i)), componente a componente. -/
theorem viavelRC_antitone : Antitone (viavelRC cs X) :=
  fun _ _ h _ hx => ⟨hx.1, hx.2.1, fun j => (h j).trans (hx.2.2 j)⟩

/-- **Metas maiores não baixam o custo ótimo** (parte (i), "price-of-hardness curve"). -/
theorem custoRC_monotone : Monotone (custoRC cs X v) :=
  fun _ _ h => biInf_mono fun _ hx => viavelRC_antitone cs X h hx

/-- **Meta zero não restringe nada além de `x ≥ 0`** (parte (ii)). -/
theorem viavelRC_zero : viavelRC cs X 0 = X ∩ {x | ∀ i, 0 ≤ x i} := by
  ext x
  exact and_congr_right fun _ => ⟨And.left, fun hx => ⟨hx, fun j => ((cs j).eta_mem_Icc hx).1⟩⟩

/-- **Meta 1 é a contraparte robusta de Soyster**: cada restrição vale no
pior caso, `Σ hi_i x_i ≤ bLo`. -/
theorem viavelRC_um :
    viavelRC cs X 1 = X ∩ {x | (∀ i, 0 ≤ x i) ∧ ∀ j, ∑ i, (cs j).hi i * x i ≤ (cs j).bLo} := by
  ext x
  refine and_congr_right fun _ => and_congr_right fun hx => forall_congr' fun j => ?_
  have h := Set.ext_iff.1 (cs j).superNivel_um x
  simp only [Restricao.superNivel, mem_ofPred_eq, hx, implies_true, true_and] at h
  exact h

/-- A mesma coisa sem a fórmula do pior caso: com meta 1, `x` satisfaz toda restrição para todos os
dados `(a, b)` da caixa. -/
theorem viavelRC_um_caixa :
    viavelRC cs X 1 = X ∩ {x | (∀ i, 0 ≤ x i) ∧
      ∀ j, ∀ d ∈ (cs j).caixa, ∑ i, d.1 i * x i ≤ d.2} := by
  ext x
  refine and_congr_right fun _ => and_congr_right fun hx => forall_congr' fun j => ?_
  simp only [Pi.one_apply, ← sub_nonpos (a := ∑ i, _ * x i)]
  rw [← (cs j).beta_eq_zero_iff_forall hx, ← (cs j).eta_eq_one_iff hx]
  exact ((cs j).eta_mem_Icc hx).2.ge_iff_eq

/-- **Subindo as metas até 1, sem chegar lá, sobra só Soyster** (parte (ii)). -/
theorem iInter_viavelRC : ⋂ t : Iio (1 : ℝ), viavelRC cs X (fun _ => t) = viavelRC cs X 1 := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro h
    have h0 := h ⟨0, mem_Iio.2 zero_lt_one⟩
    exact ⟨h0.1, h0.2.1, fun j => le_of_forall_lt fun t ht => by
      obtain ⟨s, hts, hs⟩ := exists_between ht
      exact hts.trans_le ((h ⟨s, hs⟩).2.2 j)⟩
  · exact fun h t => viavelRC_antitone cs X (fun _ => t.2.le) h

/-- **Com `X` compacto, o custo tende ao de Soyster quando todas as metas tendem a 1** (parte (ii)).
Os custos estão em `[-∞, +∞]`, então o caso sem plano de Soyster (`+∞` dos dois lados) está
incluído. O limite é por qualquer caminho com `τ ≤ 1`. -/
theorem custoRC_tendsto (hX : IsCompact X) :
    Tendsto (custoRC cs X v) (𝓝[Iic 1] 1) (𝓝 (custoRC cs X v 1)) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨s, hrs, hs⟩ := exists_between hr
    -- planos viáveis na meta `t` com custo ao menos tão baixo quanto `s`
    let K : Iio (1 : ℝ) → Set (Fin n → ℝ) := fun t =>
      superNivelTodas cs (fun _ => t) ∩ {x | ((∑ i, v i * x i : ℝ) : EReal) ≤ s}
    have hK : ∀ t, IsClosed (K t) := fun t => (isClosed_superNivelTodas cs _).inter
      (isClosed_le (continuous_coe_real_ereal.comp (by fun_prop)) continuous_const)
    have hvazio : Disjoint X (⋂ t, K t) := by
      rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro x ⟨hxX, hx⟩
      rw [mem_iInter] at hx
      have h1 : x ∈ viavelRC cs X 1 := by
        rw [← iInter_viavelRC, mem_iInter]
        exact fun t => ⟨hxX, (hx t).1⟩
      exact absurd ((iInf₂_le x h1).trans (hx ⟨0, mem_Iio.2 zero_lt_one⟩).2) (not_le.2 hs)
    have hdir : Directed (· ⊇ ·) K := by
      intro a b
      refine ⟨max a b, ?_, ?_⟩
      · exact fun x hx => ⟨⟨hx.1.1, fun j => le_trans (le_max_left a b) (hx.1.2 j)⟩, hx.2⟩
      · exact fun x hx => ⟨⟨hx.1.1, fun j => le_trans (le_max_right a b) (hx.1.2 j)⟩, hx.2⟩
    have : Nonempty (Iio (1 : ℝ)) := ⟨⟨0, mem_Iio.2 zero_lt_one⟩⟩
    obtain ⟨t, ht⟩ := hX.elim_directed_family_closed K hK hvazio hdir
    have hev : ∀ᶠ τ : Fin m → ℝ in 𝓝[Iic 1] 1, ∀ j, (t : ℝ) < τ j :=
      eventually_all.2 fun j => nhdsWithin_le_nhds
        ((continuous_apply j).continuousAt.eventually (lt_mem_nhds t.2))
    filter_upwards [hev] with τ hτ
    refine hrs.trans_le (le_iInf₂ fun x hx => ?_)
    by_contra hc
    exact ht.notMem_of_mem_left hx.1
      ⟨⟨hx.2.1, fun j => (hτ j).le.trans (hx.2.2 j)⟩, (not_le.1 hc).le⟩
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (custoRC_monotone cs X v hτ).trans_lt hr

/-! ## Exemplo -/

namespace ExemploRC

open ExemploConvex

/-- Nota de `a x ≤ b`, `a ∈ [1,2]`, `b ∈ [0,1]`, para `x ≥ 1`. -/
theorem eta_r {t : ℝ} (ht : 1 ≤ t) : r.eta ![t] = 1 / 4 + 1 / (4 * t) := by
  have h0 : 0 < t := by linarith
  rw [r.eta_de_falha_certa (by simpa using h0.le) (by simpa [r] using ht) (by simpa [r] using h0)]
  simp [r]
  field_simp
  ring

theorem um_var (x : Fin 1 → ℝ) : x = ![x 0] := by ext i; fin_cases i; rfl

/-- Com custo `-x` e uma variável: se `T` é viável e ninguém viável passa de `T`, o custo é `-T`. -/
theorem custo_eq {m : ℕ} {cs : Fin m → Restricao 1} {X : Set (Fin 1 → ℝ)} {τ : Fin m → ℝ} {T : ℝ}
    (hT : ![T] ∈ viavelRC cs X τ) (hmax : ∀ t, ![t] ∈ viavelRC cs X τ → t ≤ T) :
    custoRC cs X ![-1] τ = ((-T : ℝ) : EReal) := by
  refine le_antisymm ((iInf₂_le _ hT).trans_eq (by simp)) (le_iInf₂ fun x hx => ?_)
  rw [um_var x] at hx ⊢
  have := hmax _ hx
  simpa using this

/-- **Exemplo da curva de preço**: maximizar `x` em `[0, 2]` (custo `-x`) com `a x ≤ b`,
`a ∈ [1,2]`, `b ∈ [0,1]`. Metas `3/8`, `1/2` e `1` dão custos `-2`, `-1` e `0`: a curva cresce de
verdade, e `X = [0,2]` é compacto e convexo como os teoremas pedem. -/
theorem curva :
    custoRC (fun _ : Fin 1 => r) (Icc ![0] ![2]) ![-1] (fun _ => 3 / 8) = ((-2 : ℝ) : EReal) ∧
    custoRC (fun _ : Fin 1 => r) (Icc ![0] ![2]) ![-1] (fun _ => 1 / 2) = ((-1 : ℝ) : EReal) ∧
    custoRC (fun _ : Fin 1 => r) (Icc ![0] ![2]) ![-1] 1 = ((0 : ℝ) : EReal) := by
  have mem : ∀ t τ : ℝ, ![t] ∈ viavelRC (fun _ : Fin 1 => r) (Icc ![0] ![2]) (fun _ => τ) ↔
      (0 ≤ t ∧ t ≤ 2) ∧ τ ≤ r.eta ![t] := by
    intro t τ
    simp only [viavelRC, superNivelTodas, mem_inter_iff, mem_Icc, Pi.le_def, mem_ofPred_eq,
      Fin.forall_fin_one, Matrix.cons_val_zero]
    tauto
  refine ⟨custo_eq ?_ ?_, custo_eq ?_ ?_, ?_⟩
  · rw [mem, eta_dois]; norm_num
  · exact fun t ht => ((mem _ _).1 ht).1.2
  · rw [mem, eta_um]; norm_num
  · intro t ht
    by_contra hc
    have h1 : 1 < t := not_le.1 hc
    have h2 := ((mem _ _).1 ht).2
    rw [eta_r h1.le] at h2
    have h3 : 1 / (4 * t) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  · have h := custo_eq (τ := fun _ => 1) (T := 0) (by rw [mem, eta_zero]; norm_num) fun t ht => by
      have h1 := (mem _ _).1 ht
      have h2 : ![t] ∈ r.superNivel 1 := ⟨by simpa using h1.1.1, h1.2⟩
      rw [r.superNivel_um] at h2
      have h3 : 2 * t ≤ 0 := by simpa [r] using h2.2
      linarith
    rw [neg_zero] at h
    exact h

example : IsCompact (Icc ![(0 : ℝ)] ![2]) ∧ Convex ℝ (Icc ![(0 : ℝ)] ![2]) :=
  ⟨isCompact_Icc, convex_Icc _ _⟩

end ExemploRC

end Hardness
