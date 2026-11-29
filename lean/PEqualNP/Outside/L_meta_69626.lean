import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69626

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_69626

open PEqualNP.Outside.L_meta_69626 in
theorem PEqualNP.Outside.L_meta_69626 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13788252852 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
