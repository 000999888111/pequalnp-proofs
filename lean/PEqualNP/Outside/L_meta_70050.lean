import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70050

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [13, 11]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [16, 14]⟩,
    ⟨GateOp.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70050

open PEqualNP.Outside.L_meta_70050 in
theorem PEqualNP.Outside.L_meta_70050 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706694 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
