import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133684

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.and, [6, 11]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133684

open PEqualNP.Outside.L_meta_133684 in
theorem PEqualNP.Outside.L_meta_133684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497901 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
