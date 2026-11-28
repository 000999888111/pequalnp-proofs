import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58139.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_58139.Helpers

theorem PEqualNP.Outside.L_meta_58139 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376891 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58139.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58139.Helpers.witness]
