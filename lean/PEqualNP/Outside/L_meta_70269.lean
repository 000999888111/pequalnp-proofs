import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70269

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_70269

open PEqualNP.Outside.L_meta_70269 in
theorem PEqualNP.Outside.L_meta_70269 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950657 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
