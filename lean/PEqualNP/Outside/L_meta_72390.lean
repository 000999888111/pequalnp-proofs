import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72390

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_72390

open PEqualNP.Outside.L_meta_72390 in
theorem PEqualNP.Outside.L_meta_72390 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776737 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
