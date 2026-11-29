import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80758

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [1, 20]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [3, 25]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80758

open PEqualNP.Outside.L_meta_80758 in
theorem PEqualNP.Outside.L_meta_80758 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55199901457 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
