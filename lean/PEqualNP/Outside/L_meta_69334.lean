import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69334

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.or, [16, 11]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_69334

open PEqualNP.Outside.L_meta_69334 in
theorem PEqualNP.Outside.L_meta_69334 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42404344136 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
