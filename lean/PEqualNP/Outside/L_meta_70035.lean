import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70035

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.and, [8, 13]⟩,
    ⟨GateOp.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70035

open PEqualNP.Outside.L_meta_70035 in
theorem PEqualNP.Outside.L_meta_70035 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9705635 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
