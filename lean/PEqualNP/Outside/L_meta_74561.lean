import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74561

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [16, 12]⟩,
    ⟨GateOp.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_74561

open PEqualNP.Outside.L_meta_74561 in
theorem PEqualNP.Outside.L_meta_74561 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144303 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
