import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58166.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_58166.Helpers

theorem PEqualNP.Outside.L_meta_58166 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474807 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58166.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58166.Helpers.witness]
