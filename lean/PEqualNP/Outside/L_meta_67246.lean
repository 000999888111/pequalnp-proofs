import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67246

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [19, 22]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [24, 9]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [5, 27]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_67246

open PEqualNP.Outside.L_meta_67246 in
theorem PEqualNP.Outside.L_meta_67246 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53111872663 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
