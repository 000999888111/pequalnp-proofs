import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70294

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70294

open PEqualNP.Outside.L_meta_70294 in
theorem PEqualNP.Outside.L_meta_70294 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987619 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
