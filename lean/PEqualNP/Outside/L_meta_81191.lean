import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81191

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [15, 18]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [2, 21]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [21, 7]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [14, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_81191

open PEqualNP.Outside.L_meta_81191 in
theorem PEqualNP.Outside.L_meta_81191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24793406712 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
