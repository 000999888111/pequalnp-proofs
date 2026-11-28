import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58884.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58884.Helpers

theorem PEqualNP.Outside.L_meta_58884 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181554 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58884.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58884.Helpers.witness]
