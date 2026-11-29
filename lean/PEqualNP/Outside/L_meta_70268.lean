import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70268

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [13, 11]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.and, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_70268

open PEqualNP.Outside.L_meta_70268 in
theorem PEqualNP.Outside.L_meta_70268 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950627 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
