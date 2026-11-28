import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59101.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_59101.Helpers

theorem PEqualNP.Outside.L_meta_59101 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116798 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59101.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59101.Helpers.witness]
