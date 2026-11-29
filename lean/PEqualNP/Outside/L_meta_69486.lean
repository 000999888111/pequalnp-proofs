import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69486

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [23, 10]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_69486

open PEqualNP.Outside.L_meta_69486 in
theorem PEqualNP.Outside.L_meta_69486 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54636370134 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
