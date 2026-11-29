import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74395

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74395

open PEqualNP.Outside.L_meta_74395 in
theorem PEqualNP.Outside.L_meta_74395 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873699 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
