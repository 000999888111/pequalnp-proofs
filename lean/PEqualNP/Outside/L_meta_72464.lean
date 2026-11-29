import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72464

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_72464

open PEqualNP.Outside.L_meta_72464 in
theorem PEqualNP.Outside.L_meta_72464 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618215 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
