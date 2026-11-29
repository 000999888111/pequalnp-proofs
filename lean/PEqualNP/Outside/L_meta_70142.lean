import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70142

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [18, 15]⟩,
    ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70142

open PEqualNP.Outside.L_meta_70142 in
theorem PEqualNP.Outside.L_meta_70142 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790116 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
