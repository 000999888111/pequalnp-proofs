import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70131

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.or, [16, 11]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.and, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_70131

open PEqualNP.Outside.L_meta_70131 in
theorem PEqualNP.Outside.L_meta_70131 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789088 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
