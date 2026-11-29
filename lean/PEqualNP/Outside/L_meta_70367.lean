import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70367

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [10, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_70367

open PEqualNP.Outside.L_meta_70367 in
theorem PEqualNP.Outside.L_meta_70367 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15960097 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
