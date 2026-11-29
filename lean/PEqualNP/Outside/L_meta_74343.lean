import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74343

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [17, 16]⟩,
    ⟨GateOp.or, [18, 4]⟩], 19⟩

end PEqualNP.Outside.L_meta_74343

open PEqualNP.Outside.L_meta_74343 in
theorem PEqualNP.Outside.L_meta_74343 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32740451 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
