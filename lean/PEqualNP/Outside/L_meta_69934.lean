import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69934

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [13, 11]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69934

open PEqualNP.Outside.L_meta_69934 in
theorem PEqualNP.Outside.L_meta_69934 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9635873 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
