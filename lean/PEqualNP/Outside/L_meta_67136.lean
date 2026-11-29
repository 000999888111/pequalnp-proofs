import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67136

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [14, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_67136

open PEqualNP.Outside.L_meta_67136 in
theorem PEqualNP.Outside.L_meta_67136 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20392239007 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
