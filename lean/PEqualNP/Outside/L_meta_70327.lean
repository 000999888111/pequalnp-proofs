import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70327

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_70327

open PEqualNP.Outside.L_meta_70327 in
theorem PEqualNP.Outside.L_meta_70327 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14003431 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
