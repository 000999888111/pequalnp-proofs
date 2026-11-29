import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70071

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [16, 14]⟩,
    ⟨GateOp.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_70071

open PEqualNP.Outside.L_meta_70071 in
theorem PEqualNP.Outside.L_meta_70071 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739330 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
