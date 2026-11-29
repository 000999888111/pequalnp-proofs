import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59021.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_59021.Helpers

theorem PEqualNP.Outside.L_meta_59021 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650158 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59021.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59021.Helpers.witness]
