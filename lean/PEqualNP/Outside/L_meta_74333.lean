import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74333

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.or, [15, 4]⟩], 16⟩

end PEqualNP.Outside.L_meta_74333

open PEqualNP.Outside.L_meta_74333 in
theorem PEqualNP.Outside.L_meta_74333 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32674915 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
