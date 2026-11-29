import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70168

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [4, 14]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [16, 6]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_70168

open PEqualNP.Outside.L_meta_70168 in
theorem PEqualNP.Outside.L_meta_70168 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768896 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
