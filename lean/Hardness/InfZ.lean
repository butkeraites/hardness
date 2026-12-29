/-
# O melhor caso da violação

Definição comum a `Hardness/ClosedForm.lean` e `Hardness/CotaInferior.lean`.
-/
import Hardness.Defs

namespace Hardness.Restricao

variable {n : ℕ} (c : Restricao n)

/-- O menor valor de `Z` nos dados da caixa: `L = Σ lo_i x_i - bHi`. Para `x ≥ 0` é
o mínimo de fato: veja `isLeast_infZ_caixa` em `Hardness/CotaInferior.lean`. -/
def infZ (x : Fin n → ℝ) : ℝ := ∑ i, c.lo i * x i - c.bHi

end Hardness.Restricao
