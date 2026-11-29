import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70248

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 5]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_70248

open PEqualNP.Outside.L_meta_70248 in
theorem PEqualNP.Outside.L_meta_70248 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836646 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
