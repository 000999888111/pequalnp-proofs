import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81170

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [16, 11]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_81170

open PEqualNP.Outside.L_meta_81170 in
theorem PEqualNP.Outside.L_meta_81170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32588656028 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
