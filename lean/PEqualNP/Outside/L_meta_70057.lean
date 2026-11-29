import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70057

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.and, [11, 14]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70057

open PEqualNP.Outside.L_meta_70057 in
theorem PEqualNP.Outside.L_meta_70057 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9707745 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
