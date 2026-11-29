import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70202

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.and, [11, 6]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [16, 14]⟩,
    ⟨GateOp.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_70202

open PEqualNP.Outside.L_meta_70202 in
theorem PEqualNP.Outside.L_meta_70202 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771041 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
