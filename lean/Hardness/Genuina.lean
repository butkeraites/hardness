/-
# Incerteza genuína

Definição comum a `Hardness/ConvexKKTDefs.lean` e `Hardness/AxiomasRestricao.lean`.
-/
import Hardness.Defs

namespace Hardness.Restricao

variable {n : ℕ} (c : Restricao n)

/-- Incerteza de verdade em `x`: algum termo tem largura positiva, `(hi_i - lo_i) x_i > 0` ou
`bHi - bLo > 0` (Definição "genuine interval uncertainty"). -/
def Genuina (x : Fin n → ℝ) : Prop := (∃ i, 0 < (c.hi i - c.lo i) * x i) ∨ 0 < c.bHi - c.bLo

end Hardness.Restricao
