import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67180

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [17, 14]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.and, [20, 11]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [22, 3]⟩,
    ⟨GateOp.and, [23, 6]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [25, 8]⟩,
    ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_67180

open PEqualNP.Outside.L_meta_67180 in
theorem PEqualNP.Outside.L_meta_67180 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19788672929 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
