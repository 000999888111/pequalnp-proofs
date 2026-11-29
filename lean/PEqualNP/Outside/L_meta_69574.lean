import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69574

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [22, 10]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [20, 6]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_69574

open PEqualNP.Outside.L_meta_69574 in
theorem PEqualNP.Outside.L_meta_69574 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42393036712 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
