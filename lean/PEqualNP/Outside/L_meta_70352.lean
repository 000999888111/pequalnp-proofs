import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70352

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70352

open PEqualNP.Outside.L_meta_70352 in
theorem PEqualNP.Outside.L_meta_70352 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15863939 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
