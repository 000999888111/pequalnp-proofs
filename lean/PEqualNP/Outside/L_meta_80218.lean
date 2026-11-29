import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80218

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [23, 7]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [27, 19]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80218

open PEqualNP.Outside.L_meta_80218 in
theorem PEqualNP.Outside.L_meta_80218 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42380506003 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
