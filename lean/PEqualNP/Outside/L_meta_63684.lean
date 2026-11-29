import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63684

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_63684

open PEqualNP.Outside.L_meta_63684 in
theorem PEqualNP.Outside.L_meta_63684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16223297 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
