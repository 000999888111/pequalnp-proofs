import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70212

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70212

open PEqualNP.Outside.L_meta_70212 in
theorem PEqualNP.Outside.L_meta_70212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771109 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
