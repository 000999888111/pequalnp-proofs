import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70363

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [7, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.and, [14, 4]⟩,
    ⟨GateOp.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70363

open PEqualNP.Outside.L_meta_70363 in
theorem PEqualNP.Outside.L_meta_70363 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15897699 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
