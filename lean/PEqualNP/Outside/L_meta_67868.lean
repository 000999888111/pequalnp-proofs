import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67868

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.and, [17, 16]⟩,
    ⟨GateOp.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_67868

open PEqualNP.Outside.L_meta_67868 in
theorem PEqualNP.Outside.L_meta_67868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53838229504 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
