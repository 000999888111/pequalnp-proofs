import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70360

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.and, [14, 10]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_70360

open PEqualNP.Outside.L_meta_70360 in
theorem PEqualNP.Outside.L_meta_70360 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895651 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
