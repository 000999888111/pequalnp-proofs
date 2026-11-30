import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81012

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [23, 4]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 22]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_81012

open PEqualNP.Outside.L_meta_81012 in
theorem PEqualNP.Outside.L_meta_81012 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53659384614 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
