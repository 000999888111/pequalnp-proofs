import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70217

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [12, 5]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_70217

open PEqualNP.Outside.L_meta_70217 in
theorem PEqualNP.Outside.L_meta_70217 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803809 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
