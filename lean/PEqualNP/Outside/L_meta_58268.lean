import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58268.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58268.Helpers

theorem PEqualNP.Outside.L_meta_58268 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270651068 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58268.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_58268.Helpers.witness]
