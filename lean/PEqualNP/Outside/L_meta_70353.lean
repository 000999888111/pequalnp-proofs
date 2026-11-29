import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70353

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [18, 14]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_70353

open PEqualNP.Outside.L_meta_70353 in
theorem PEqualNP.Outside.L_meta_70353 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895584 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
