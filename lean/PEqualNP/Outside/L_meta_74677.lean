import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74677

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [11, 14]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩,
    ⟨GateOp.or, [18, 12]⟩], 19⟩

end PEqualNP.Outside.L_meta_74677

open PEqualNP.Outside.L_meta_74677 in
theorem PEqualNP.Outside.L_meta_74677 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541615 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
