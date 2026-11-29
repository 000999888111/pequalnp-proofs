import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81062

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [24, 25]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [27, 28]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_81062

open PEqualNP.Outside.L_meta_81062 in
theorem PEqualNP.Outside.L_meta_81062 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62637378553 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
