import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70323

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [20, 15]⟩,
    ⟨GateOp.or, [21, 17]⟩,
    ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_70323

open PEqualNP.Outside.L_meta_70323 in
theorem PEqualNP.Outside.L_meta_70323 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14001382 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
