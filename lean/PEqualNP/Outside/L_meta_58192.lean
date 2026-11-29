import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58192

open PEqualNP.CircuitLowerBounds

def certificate : Circuit where
  gates := [
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [17, 12]⟩
  ]
  output := 18

end PEqualNP.Outside.L_meta_58192

theorem PEqualNP.Outside.L_meta_58192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6508221 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58192.certificate, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58192.certificate]
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
