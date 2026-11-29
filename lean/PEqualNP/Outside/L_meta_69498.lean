import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69498

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [22, 1]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.or, [24, 3]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [27, 8]⟩,
    ⟨GateOp.or, [28, 18]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69498

open PEqualNP.Outside.L_meta_69498 in
theorem PEqualNP.Outside.L_meta_69498 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25448312295 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
