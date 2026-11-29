import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70341

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [18, 14]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_70341

open PEqualNP.Outside.L_meta_70341 in
theorem PEqualNP.Outside.L_meta_70341 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15830081 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
