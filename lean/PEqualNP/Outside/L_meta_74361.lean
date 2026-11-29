import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74361

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [16, 15]⟩,
    ⟨GateOp.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_74361

open PEqualNP.Outside.L_meta_74361 in
theorem PEqualNP.Outside.L_meta_74361 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32805987 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
