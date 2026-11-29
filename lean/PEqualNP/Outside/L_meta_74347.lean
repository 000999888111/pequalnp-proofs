import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74347

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.or, [17, 4]⟩], 18⟩

end PEqualNP.Outside.L_meta_74347

open PEqualNP.Outside.L_meta_74347 in
theorem PEqualNP.Outside.L_meta_74347 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742497 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
