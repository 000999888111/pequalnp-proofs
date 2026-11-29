import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80944

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.or, [25, 9]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [28, 19]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80944

open PEqualNP.Outside.L_meta_80944 in
theorem PEqualNP.Outside.L_meta_80944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65964260619 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
