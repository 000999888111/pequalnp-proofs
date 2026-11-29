import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69494

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.and, [7, 17]⟩,
    ⟨GateOp.or, [15, 14]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [9, 20]⟩,
    ⟨GateOp.and, [19, 22]⟩,
    ⟨GateOp.or, [12, 23]⟩,
    ⟨GateOp.or, [18, 24]⟩,
    ⟨GateOp.or, [25, 23]⟩,
    ⟨GateOp.and, [21, 25]⟩], 27⟩

end PEqualNP.Outside.L_meta_69494

open PEqualNP.Outside.L_meta_69494 in
theorem PEqualNP.Outside.L_meta_69494 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39015959105 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
