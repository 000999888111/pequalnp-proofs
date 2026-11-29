import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70351

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [13, 12]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_70351

open PEqualNP.Outside.L_meta_70351 in
theorem PEqualNP.Outside.L_meta_70351 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15863907 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
