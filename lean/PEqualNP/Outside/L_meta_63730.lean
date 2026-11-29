import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63730

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_63730

open PEqualNP.Outside.L_meta_63730 in
theorem PEqualNP.Outside.L_meta_63730 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228483 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
