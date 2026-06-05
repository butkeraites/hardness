# Postulate ledger (backlog E3-S15)

Every `postulate` in `formal/` is a **debt**: a typed assumption that must be discharged
(replaced by a proof, or by a lemma imported from the chosen foundation library) before the
theorem that depends on it can be marked *fully formalized*. A theorem in E3-S09…S13 counts as
done only when **zero** postulates appear in its dependency cone.

CI (planned, E3-S15) greps for `postulate` and fails if any appears in the cone of a
"fully formalized" theorem. Until the foundation (ADR 0002) is chosen and built, the interface
postulates below are expected and tracked, not yet errors.

## Open postulates

| Module | Name | Stands for | Discharge target | Owner |
|---|---|---|---|---|
| `Reals.Interface` | `ℝ`, `0ℝ`, `1ℝ`, `_+_`, `_*_`, `_≤_` | The ordered-field carrier of the reals | Provided by the foundation library chosen in ADR 0002 | — |
| `Reals.Interface` | `≤-refl`, `≤-trans`, `+-mono-≤`, `0≤1` | Order axioms / field-order compatibility | Library lemmas (E3-S02) | — |
| `Reals.Interface` | `sup`, `sup-mono` | Supremum over the unit box, for brittleness β | Construct + prove in E3-S02 | — |
| `Reals.Interface` | `∫`, `∫-mono`, `∫-nonneg`, `∫-bounded-1` | Definite integral over [0,1] and its monotonicity/bounds | Construct + prove in E3-S03 (the highest-risk story) | — |

## Status

- **Count of open postulates:** 16 (all in `Reals.Interface`, by design — this is the scaffold).
- **Theorems marked fully formalized:** none yet.
- **Next:** execute ADR 0002 to pick the foundation, then begin discharging the E3-S02 (reals/sup)
  postulates, then E3-S03 (integral).
