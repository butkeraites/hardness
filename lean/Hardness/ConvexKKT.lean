/-
# KKT para `RC(τ)`

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`, Teorema `thm:opt-kkt`. A
incerteza de verdade em `x*` é pedida em toda restrição com `sup Z_j(x*) ≥ 0`. Pedi-la só nas que
têm `η_j(x*) = τ_j` não basta: veja `ContraRC.kkt_falso`.
-/
import Hardness.ConvexFarkas
import Hardness.ConvexGrad

open MeasureTheory Set Filter Topology

namespace Hardness

namespace Restricao

variable {n : ℕ} (c : Restricao n)

/-- Basta um dos dois ramos para cumprir a meta. -/
theorem le_eta_de_ramo {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : τ ≤ 1)
    (h : c.supZ x ≤ 0 ∨ c.psi x τ ≤ 0) : τ ≤ c.eta x := by
  have : x ∈ c.superNivel τ := by
    rw [c.superNivel_eq_uniao hτ]
    exact h.elim (fun k => Or.inl ⟨hx, k⟩) fun k => Or.inr ⟨hx, k⟩
  exact this.2

/-- Restrição ativa com meta menor que 1: `sup Z > 0` e `ψ = 0`. -/
theorem ativa {x : Fin n → ℝ} {τ : ℝ} (hτ : τ < 1) (h : c.eta x = τ) :
    0 < c.supZ x ∧ c.psi x τ = 0 := by
  have hb : 0 < c.beta x := by
    by_contra hc
    rw [eta, ite_eq_right hc] at h
    exact hτ.ne' h
  have hs : 0 < c.supZ x := by
    by_contra hc
    rw [beta, max_eq_right (not_lt.1 hc)] at hb
    exact lt_irrefl _ hb
  have hbs : c.beta x = c.supZ x := max_eq_left hs.le
  refine ⟨hs, ?_⟩
  rw [eta, ite_eq_left hb, hbs] at h
  rw [psi, ← h]
  field_simp
  ring

/-- **A direção do ponto estrito desce `ψ`** numa restrição ativa, qualquer que seja o ramo da
qualificação. No ramo `sup Z(y) < 0`, o segmento cruza `sup Z = 0`, onde `ψ` já ficou negativa um
pouco antes. -/
theorem dpsi_neg_de_estrito {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {τ : ℝ}
    (hτ : τ < 1) (ha : c.eta x = τ) (hg : c.Genuina x)
    (h : c.supZ y < 0 ∨ c.psi y τ < 0) : c.dpsi x τ (y - x) < 0 := by
  obtain ⟨hs, hψ⟩ := c.ativa hτ ha
  -- basta um ponto do segmento com `ψ < 0`
  have basta : ∀ t : ℝ, 0 < t → c.psi (x + t • (y - x)) τ < 0 → c.dpsi x τ (y - x) < 0 := by
    intro t ht h1
    have h2 := c.dpsi_le hg τ (y - x) ht
    rw [hψ, sub_zero] at h2
    by_contra hc
    have := mul_nonneg ht.le (not_lt.1 hc)
    linarith
  rcases h with h | h
  · -- cruzamento em `x + s (y - x)`
    obtain ⟨s, hsdef⟩ : ∃ s, s = c.supZ x / (c.supZ x - c.supZ y) := ⟨_, rfl⟩
    have hd : 0 < c.supZ x - c.supZ y := by linarith
    have hs0 : 0 < s := hsdef ▸ div_pos hs hd
    have hs1 : s < 1 := by rw [hsdef, div_lt_one hd]; linarith
    have hsd : s * (c.supZ x - c.supZ y) = c.supZ x := by rw [hsdef]; field_simp
    have hsl : ∑ i, c.hi i * (y - x) i = c.supZ y - c.supZ x := by
      have := c.supZ_reta x (y - x) 1
      rw [one_smul, add_sub_cancel] at this
      linarith
    obtain ⟨z, hz⟩ : ∃ z, z = x + s • (y - x) := ⟨_, rfl⟩
    have hzi : ∀ i, z i = (1 - s) * x i + s * y i := fun i => by
      simp [hz]; ring
    have hz0 : ∀ i, 0 ≤ z i := fun i => by
      rw [hzi]
      exact add_nonneg (mul_nonneg (by linarith) (hx i)) (mul_nonneg hs0.le (hy i))
    have hzs : c.supZ z = 0 := by rw [hz, supZ_reta, hsl]; linarith
    have hzg : c.Genuina z := by
      refine hg.imp (fun ⟨i, hi⟩ => ⟨i, ?_⟩) id
      have hw : 0 < c.hi i - c.lo i := by
        rcases (sub_nonneg.2 (c.lo_le_hi i)).lt_or_eq with k | k
        · exact k
        · rw [← k, zero_mul] at hi; exact absurd hi (lt_irrefl _)
      have hxi : 0 < x i := pos_of_mul_pos_right hi hw.le
      refine mul_pos hw ?_
      rw [hzi]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hxi) (mul_nonneg hs0.le (hy i))
    have hzψ : c.psi z τ = 0 := by
      rw [psi, hzs, (c.EZpos_eq_zero_iff hz0).2 hzs.le]; ring
    have hzd : c.dpsi z τ (x - y) < 0 := by
      have e : c.dpsi z τ (x - y) = -((1 - τ) * (c.supZ x - c.supZ y)) := by
        have h1 : c.supZ x - c.supZ y = ∑ i, c.hi i * (x - y) i := by
          have : ∑ i, c.hi i * (x - y) i = -∑ i, c.hi i * (y - x) i := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
          rw [this, hsl]; ring
        rw [dpsi_apply, h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [c.exposicao_eq_zero hz0 hzs.le]; ring
      rw [e]
      exact neg_neg_of_pos (mul_pos (by linarith) hd)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < s := nhdsWithin_le_nhds (gt_mem_nhds hs0)
    obtain ⟨t, h1, h2⟩ := ((c.psi_desce hzg hzd).and hev).exists
    refine basta (s - t) (by linarith) ?_
    have e : x + (s - t) • (y - x) = z + t • (x - y) := by rw [hz]; module
    rw [e]
    linarith
  · exact basta 1 one_pos (by rwa [one_smul, add_sub_cancel])

/-- **Passo pequeno mantém a meta**: se `ψ` desce na direção `e` quando a restrição é ativa, a meta
continua valendo logo depois de `x`. O caso `sup Z(x) = 0` é o que exige incerteza de verdade. -/
theorem meta_perto {x e : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : τ < 1) (hv : τ ≤ c.eta x)
    (hg : 0 ≤ c.supZ x → c.Genuina x) (hd : c.eta x = τ → c.dpsi x τ e < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, c.supZ (x + t • e) ≤ 0 ∨ c.psi (x + t • e) τ ≤ 0 := by
  have hr : Continuous fun t : ℝ => x + t • e := by fun_prop
  rcases lt_trichotomy (c.supZ x) 0 with hs | hs | hs
  · have h1 : ∀ᶠ t : ℝ in 𝓝 0, c.supZ (x + t • e) < 0 :=
      (c.continuous_supZ.comp hr).continuousAt.eventually (gt_mem_nhds (by simpa using hs))
    exact Eventually.filter_mono nhdsWithin_le_nhds h1 |>.mono fun t ht => Or.inl ht.le
  · have hψ : c.psi x τ = 0 := by
      rw [psi, hs, (c.EZpos_eq_zero_iff hx).2 hs.le]; ring
    rcases le_or_gt (∑ i, c.hi i * e i) 0 with hh | hh
    · filter_upwards [self_mem_nhdsWithin] with t ht
      left
      rw [supZ_reta, hs, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hh
    · have h1 : c.dpsi x τ e < 0 := by
        have : c.dpsi x τ e = -((1 - τ) * ∑ i, c.hi i * e i) := by
          rw [dpsi_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [c.exposicao_eq_zero hx hs.le]; ring
        rw [this]
        exact neg_neg_of_pos (mul_pos (by linarith) hh)
      exact (c.psi_desce (hg hs.ge) h1).mono fun t ht => Or.inr (by linarith)
  · rcases hv.lt_or_eq with hlt | heq
    · have hψ : c.psi x τ < 0 := by
        have hbs : c.beta x = c.supZ x := max_eq_left hs.le
        rw [eta, hbs, ite_eq_left hs, lt_sub_comm, div_lt_iff₀ hs] at hlt
        rw [psi]; linarith
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, c.psi (x + t • e) τ < 0 :=
        ((c.continuous_psi τ).comp hr).continuousAt.eventually (gt_mem_nhds (by simpa using hψ))
      exact Eventually.filter_mono nhdsWithin_le_nhds h1 |>.mono fun t ht => Or.inr ht.le
    · have h1 := (c.ativa hτ heq.symm).2
      exact (c.psi_desce (hg hs.le) (hd heq.symm)).mono fun t ht => Or.inr (by linarith)

end Restricao

variable {k m n : ℕ}

/-- **KKT para `RC(τ)`** (Teorema `thm:opt-kkt`). `X = {A x ≤ d}` dentro do ortante, `τ ∈ [0,1)`,
`x` ótimo, e um ponto `y ∈ X` com `sup Z_j(y) < 0` ou `ψ_j(y) < 0` para cada `j`. A incerteza de
verdade em `x` é pedida sempre que `sup Z_j(x) ≥ 0`, o que inclui `sup Z_j(x) = 0`. Então existem
`λ ≥ 0` nas restrições com `η_j(x) = τ_j` e `μ ≥ 0` nas linhas ativas de `X` com
`v = Σ_j λ_j [(1-τ_j) hi_j - E[a_j 1{Z_j > 0}]] - Aᵀ μ`. -/
theorem kkt (cs : Fin m → Restricao n) (A : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (v : Fin n → ℝ)
    (τ : Fin m → ℝ) (x : Fin n → ℝ) (hX : ∀ y ∈ poliedro A d, ∀ i, 0 ≤ y i)
    (hτ : ∀ j, τ j ∈ Ico (0 : ℝ) 1) (hopt : Otimo cs (poliedro A d) v τ x)
    (hq : PontoEstrito cs (poliedro A d) τ)
    (hg : ∀ j, 0 ≤ (cs j).supZ x → (cs j).Genuina x) :
    ∃ lam mu, Multiplicadores cs A d v τ x lam mu := by
  classical
  obtain ⟨⟨hxX, hx0, hxη⟩, hmin⟩ := hopt
  obtain ⟨y, hyX, hy⟩ := hq
  let V : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, v i • LinearMap.proj i
  have hV : ∀ e, V e = ∑ i, v i * e i := fun e => by simp [V]
  let L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun l => ∑ i, A l i • LinearMap.proj i
  have hL : ∀ l e, L l e = ∑ i, A l i * e i := fun l e => by simp [L]
  have hyd : ∀ l, L l x = d l → L l (y - x) ≤ 0 := fun l hl => by
    rw [map_sub, hl, sub_nonpos, hL]; exact hyX l
  have hyψ : ∀ j, (cs j).eta x = τ j → (cs j).dpsi x (τ j) (y - x) < 0 := fun j hj =>
    (cs j).dpsi_neg_de_estrito hx0 (hX y hyX) (hτ j).2 hj
      (hg j ((cs j).ativa (hτ j).2 hj).1.le) (hy j)
  -- direções estritamente descendentes nas metas ativas são viáveis num passo pequeno
  have hestr : ∀ e, (∀ l, L l x = d l → L l e ≤ 0) →
      (∀ j, (cs j).eta x = τ j → (cs j).dpsi x (τ j) e < 0) → 0 ≤ V e := by
    intro e he1 he2
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, L l (x + t • e) ≤ d l := by
      refine eventually_all.2 fun l => ?_
      rcases (show L l x ≤ d l by rw [hL]; exact hxX l).lt_or_eq with hlt | heq
      · have hc : Continuous fun t : ℝ => L l (x + t • e) := by
          simp only [map_add, map_smul, smul_eq_mul]; fun_prop
        have : ∀ᶠ t : ℝ in 𝓝 0, L l (x + t • e) < d l :=
          hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))
        exact Eventually.filter_mono nhdsWithin_le_nhds this |>.mono fun t ht => ht.le
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [map_add, map_smul, smul_eq_mul, heq]
        linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (he1 l heq)]
    have h2 := eventually_all.2 fun j =>
      (cs j).meta_perto (e := e) hx0 (hτ j).2 (hxη j) (hg j) (he2 j)
    obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have hmem : x + t • e ∈ poliedro A d := fun l => by rw [← hL]; exact ht1 l
    have hpos := hX _ hmem
    have h3 := hmin _ ⟨hmem, hpos, fun j =>
      (cs j).le_eta_de_ramo hpos (hτ j).2.le (ht2 j)⟩
    rw [← hV, ← hV, map_add, map_smul, smul_eq_mul] at h3
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * V e) ht0'
  -- o mesmo com desigualdades largas, somando um pouco da direção `y - x`
  have hlargo : ∀ e, (∀ l, L l x = d l → L l e ≤ 0) →
      (∀ j, (cs j).eta x = τ j → (cs j).dpsi x (τ j) e ≤ 0) → 0 ≤ V e := by
    intro e he1 he2
    have hlim : Tendsto (fun s : ℝ => V (e + s • (y - x))) (𝓝[>] 0) (𝓝 (V e)) := by
      have hc : Continuous fun s : ℝ => V (e + s • (y - x)) := by
        simp only [map_add, map_smul, smul_eq_mul]; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    refine hestr _ (fun l hl => ?_) fun j hj => ?_
    · rw [map_add, map_smul, smul_eq_mul]
      linarith [he1 l hl, mul_nonpos_of_nonneg_of_nonpos hs0.le (hyd l hl)]
    · rw [map_add, map_smul, smul_eq_mul]
      linarith [he2 j hj, mul_neg_of_pos_of_neg hs0 (hyψ j hj)]
  -- Farkas, com as linhas inativas trocadas por zero
  let a : Fin m ⊕ Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ := Sum.elim
    (fun j => if (cs j).eta x = τ j then (cs j).dpsi x (τ j) else 0)
    (fun l => if L l x = d l then L l else 0)
  obtain ⟨r, hr, hrep⟩ := farkas Finset.univ a (-V) fun e he => by
    have : 0 ≤ V e := by
      refine hlargo e (fun l hl => ?_) fun j hj => ?_
      · have := he (Sum.inr l) (Finset.mem_univ _)
        simpa only [a, Sum.elim_inr, hl, ite_true] using this
      · have := he (Sum.inl j) (Finset.mem_univ _)
        simpa only [a, Sum.elim_inl, hj, ite_true] using this
    simpa using this
  refine ⟨fun j => if (cs j).eta x = τ j then r (Sum.inl j) else 0,
    fun l => if L l x = d l then r (Sum.inr l) else 0, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · intro j; split_ifs; exacts [hr _, le_rfl]
  · intro j hj
    by_contra hc
    exact hj (ite_eq_right hc)
  · intro l; split_ifs; exacts [hr _, le_rfl]
  · intro l hl
    by_contra hc
    exact hl (ite_eq_right (by rwa [hL]))
  · have h := hrep (Pi.single i 1)
    rw [Fintype.sum_sum_type] at h
    have e1 : V (Pi.single i 1) = v i := by simp [hV, Pi.single_apply]
    have e2 : ∀ j, r (Sum.inl j) * a (Sum.inl j) (Pi.single i 1)
        = -((if (cs j).eta x = τ j then r (Sum.inl j) else 0)
          * ((1 - τ j) * (cs j).hi i - (cs j).exposicao x i)) := by
      intro j
      simp only [a, Sum.elim_inl]
      split_ifs
      · rw [Restricao.dpsi_apply]
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      · simp
    have e3 : ∀ l, r (Sum.inr l) * a (Sum.inr l) (Pi.single i 1)
        = (if L l x = d l then r (Sum.inr l) else 0) * A l i := by
      intro l
      simp only [a, Sum.elim_inr]
      split_ifs
      · simp [hL, Pi.single_apply]
      · simp
    simp only [e2, e3, Finset.sum_neg_distrib, LinearMap.neg_apply, e1] at h
    linarith

end Hardness
