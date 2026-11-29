import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69280

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_69280

open PEqualNP.Outside.L_meta_69280 in
theorem PEqualNP.Outside.L_meta_69280 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3031497126 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
