import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59119

open PEqualNP.CircuitLowerBounds

-- Inputs 1 and 3 share the exclusion of inputs 2 and 4.
-- When input 1 is absent, inputs 0 and 5 are also excluded in that branch.
-- The disjunction of inputs 1 and 3 also excludes pairs in the input 2 branch.
def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.and, [9, 12]⟩,
    ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 17]⟩,
    ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_59119

theorem PEqualNP.Outside.L_meta_59119 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181814 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_59119.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_59119.witness]
