import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69924

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [2, 11]⟩,
    ⟨GateOp.and, [5, 12]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [10, 17]⟩,
    ⟨GateOp.or, [18, 15]⟩], 19⟩

end PEqualNP.Outside.L_meta_69924

open PEqualNP.Outside.L_meta_69924 in
theorem PEqualNP.Outside.L_meta_69924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9604162 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
