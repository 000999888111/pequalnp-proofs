import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74321

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [13, 5]⟩,
    ⟨GateOp.and, [11, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_74321

open PEqualNP.Outside.L_meta_74321 in
theorem PEqualNP.Outside.L_meta_74321 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32607265 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
