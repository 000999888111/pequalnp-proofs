import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67002

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [25, 4]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [28, 17]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_67002

open PEqualNP.Outside.L_meta_67002 in
theorem PEqualNP.Outside.L_meta_67002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56790198914 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
