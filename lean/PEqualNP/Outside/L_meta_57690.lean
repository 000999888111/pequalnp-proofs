import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57690.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_57690.Helpers

theorem PEqualNP.Outside.L_meta_57690 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274843814 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57690.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_57690.Helpers.witness]
