import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69294

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [0, 23]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69294

open PEqualNP.Outside.L_meta_69294 in
theorem PEqualNP.Outside.L_meta_69294 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33736448360 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
