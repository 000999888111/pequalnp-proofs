import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58449.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58449.Helpers

theorem PEqualNP.Outside.L_meta_58449 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58449.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58449.Helpers.witness]
