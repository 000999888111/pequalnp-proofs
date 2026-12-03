import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133666

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [15, 12]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [14, 18]⟩,
    ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_133666

open PEqualNP.Outside.L_meta_133666 in
theorem PEqualNP.Outside.L_meta_133666 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495655 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
