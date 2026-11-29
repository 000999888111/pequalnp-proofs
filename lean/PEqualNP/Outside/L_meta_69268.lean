import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69268

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [26, 10]⟩,
    ⟨GateOp.and, [5, 27]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [29, 18]⟩,
    ⟨GateOp.or, [30, 21]⟩,
    ⟨GateOp.or, [31, 25]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_69268

open PEqualNP.Outside.L_meta_69268 in
theorem PEqualNP.Outside.L_meta_69268 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55531100546 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
