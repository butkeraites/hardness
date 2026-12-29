/-
# A nota média ponderada não tem superníveis convexos

Fonte: `docs/Study_of_hardness/sections/optimization_over_hardness.tex`.
A nota ponderada não é quase-côncava em geral. São dois contraexemplos, com uma variável, duas
restrições e pesos `1/2`:

* `cs₁`, o do texto do artigo: `Z₁ = x - U` e `Z₂ = 2 - x - V`, com `U, V` uniformes em `[0, 1/2]`.
  Só o lado direito é incerto (os coeficientes `1` e `-1` são intervalos de largura zero, que o
  modelo permite);
* `cs₂`: todos os intervalos têm largura positiva, para mostrar que a falha não vem da
  degenerescência.
-/
import Hardness.Convex

open Set

namespace Hardness

namespace ExemploMedia

/-- Duas restrições com o mesmo peso. -/
noncomputable def meio : Pesos 2 where
  peso _ := 1 / 2
  pos _ := by norm_num
  soma := by norm_num

/-- Restrição `a x ≤ b` com uma variável. -/
def linha (l h bl bh : ℝ) (h₁ : l ≤ h) (h₂ : bl ≤ bh) : Restricao 1 where
  lo _ := l
  hi _ := h
  bLo := bl
  bHi := bh
  lo_le_hi _ := h₁
  bLo_le_bHi := h₂

theorem eta_linha {l h bl bh : ℝ} (h₁ : l ≤ h) (h₂ : bl ≤ bh) {t : ℝ} (ht : 0 ≤ t)
    (hf : 0 ≤ l * t - bh) (hs : 0 < h * t - bl) :
    (linha l h bl bh h₁ h₂).eta ![t]
      = 1 - ((l + h) / 2 * t - (bl + bh) / 2) / (h * t - bl) := by
  rw [Restricao.eta_de_falha_certa _ (by simpa using ht) (by simpa [linha] using hf)
    (by simpa [linha] using hs)]
  simp [linha]

theorem eta_linha_um {l h bl bh : ℝ} (h₁ : l ≤ h) (h₂ : bl ≤ bh) {t : ℝ} (hs : h * t - bl ≤ 0) :
    (linha l h bl bh h₁ h₂).eta ![t] = 1 :=
  Restricao.eta_de_protegido _ (by simpa [linha] using hs)

/-- `Z₁ = x - U` e `Z₂ = 2 - x - V`: em `Z₂`, `b = V - 2 ∈ [-2, -3/2]`. -/
noncomputable def cs₁ : Fin 2 → Restricao 1 :=
  ![linha 1 1 0 (1 / 2) le_rfl (by norm_num), linha (-1) (-1) (-2) (-3 / 2) le_rfl (by norm_num)]

/-- As duas violações são mesmo `x - U` e `2 - x - V`, com `U = u/2`, `V = v/2` e `u, v` uniformes
em `[0,1]`. -/
theorem Z_cs₁ (t : ℝ) (u : Fin 2 → ℝ) :
    (cs₁ 0).Z ![t] u = t - u 0 / 2 ∧ (cs₁ 1).Z ![t] u = 2 - t - u 0 / 2 := by
  constructor <;> simp [cs₁, linha, Restricao.Z, Restricao.coef, Restricao.rhs] <;> ring

/-- As três notas médias: `9/16`, `1/4`, `9/16`. -/
theorem medias_cs₁ : etaPond meio cs₁ ![0] = 9 / 16 ∧ etaPond meio cs₁ ![1] = 1 / 4 ∧
    etaPond meio cs₁ ![2] = 9 / 16 := by
  simp only [etaPond, Fin.sum_univ_two, meio, cs₁, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [eta_linha_um _ _ (by norm_num), eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num),
      eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num), eta_linha_um _ _ (by norm_num)]
    norm_num

/-- `a₁ ∈ [3/4, 5/4]`, `b₁ ∈ [0, 1/2]`; `a₂ ∈ [-5/4, -3/4]`, `b₂ ∈ [-3/2, -5/4]`. -/
noncomputable def cs₂ : Fin 2 → Restricao 1 :=
  ![linha (3 / 4) (5 / 4) 0 (1 / 2) (by norm_num) (by norm_num),
    linha (-5 / 4) (-3 / 4) (-3 / 2) (-5 / 4) (by norm_num) (by norm_num)]

/-- As três notas médias: `13/24`, `9/20`, `13/20`. -/
theorem medias_cs₂ : etaPond meio cs₂ ![0] = 13 / 24 ∧ etaPond meio cs₂ ![1] = 9 / 20 ∧
    etaPond meio cs₂ ![2] = 13 / 20 := by
  simp only [etaPond, Fin.sum_univ_two, meio, cs₂, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [eta_linha_um _ _ (by norm_num), eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num),
      eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num), eta_linha_um _ _ (by norm_num)]
    norm_num

/-- Um vale no meio do segmento `[0, 2]` quebra a convexidade. -/
theorem nao_convexo_de_vale {f : (Fin 1 → ℝ) → ℝ} {τ : ℝ} (h0 : τ ≤ f ![0]) (h2 : τ ≤ f ![2])
    (h1 : f ![1] < τ) : ¬ Convex ℝ {x : Fin 1 → ℝ | (∀ i, 0 ≤ x i) ∧ τ ≤ f x} := by
  intro hc
  have h := hc (x := ![0]) ⟨by simp, h0⟩ (y := ![2]) ⟨by simp, h2⟩
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • ![(0 : ℝ)] + (1 / 2 : ℝ) • ![(2 : ℝ)] = ![1] := by
    ext i; fin_cases i; simp
  rw [e] at h
  exact absurd h.2 (not_le.2 h1)

/-- **O supernível da nota média pode não ser convexo**, nível `9/16`. -/
theorem media_nao_convexa :
    ¬ Convex ℝ {x : Fin 1 → ℝ | (∀ i, 0 ≤ x i) ∧ 9 / 16 ≤ etaPond meio cs₁ x} :=
  nao_convexo_de_vale medias_cs₁.1.ge medias_cs₁.2.2.ge (by rw [medias_cs₁.2.1]; norm_num)

/-- **O mesmo com todos os intervalos de largura positiva**, nível `13/24`. -/
theorem media_nao_convexa_largura_positiva :
    (∀ j, (∀ i, (cs₂ j).lo i < (cs₂ j).hi i) ∧ (cs₂ j).bLo < (cs₂ j).bHi) ∧
      ¬ Convex ℝ {x : Fin 1 → ℝ | (∀ i, 0 ≤ x i) ∧ 13 / 24 ≤ etaPond meio cs₂ x} := by
  refine ⟨fun j => ?_, nao_convexo_de_vale medias_cs₂.1.ge (by rw [medias_cs₂.2.2]; norm_num)
    (by rw [medias_cs₂.2.1]; norm_num)⟩
  fin_cases j <;> norm_num [cs₂, linha]

/-- **A nota média não é quase-côncava em geral**: a negação do enunciado universal. -/
theorem media_nao_quasiconcava :
    ¬ ∀ (m n : ℕ) (w : Pesos m) (cs : Fin m → Restricao n),
      QuasiconcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (etaPond w cs) :=
  fun h => media_nao_convexa (h 2 1 meio cs₁ (9 / 16))

/-- **Contraste, com as mesmas restrições**: o mínimo das notas, ao nível `1/5`, tem supernível que
contém `x = 3/4` e `x = 5/4` e não contém `x = 0` nem `x = 2`; pelo teorema `quasiconcaveOn_min` ele
é convexo. Serve de exemplo não trivial para `convex_superNivelTodas` e `quasiconcaveOn_min`. -/
theorem minimo_nao_trivial :
    ![3 / 4] ∈ superNivelTodas cs₁ (fun _ => 1 / 5) ∧
    ![5 / 4] ∈ superNivelTodas cs₁ (fun _ => 1 / 5) ∧
    ![0] ∉ superNivelTodas cs₁ (fun _ => 1 / 5) ∧
    ![2] ∉ superNivelTodas cs₁ (fun _ => 1 / 5) ∧
    Convex ℝ (superNivelTodas cs₁ fun _ => 1 / 5) := by
  refine ⟨⟨by simp; norm_num, ?_⟩, ⟨by simp; norm_num, ?_⟩, fun h => ?_, fun h => ?_,
    convex_superNivelTodas _ _⟩
  · rw [Fin.forall_fin_two]
    simp only [cs₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num),
      eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [Fin.forall_fin_two]
    simp only [cs₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num),
      eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have := h.2 1
    simp only [cs₁, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)] at this
    norm_num at this
  · have := h.2 0
    simp only [cs₁, Matrix.cons_val_zero] at this
    rw [eta_linha _ _ (by norm_num) (by norm_num) (by norm_num)] at this
    norm_num at this

end ExemploMedia

end Hardness
