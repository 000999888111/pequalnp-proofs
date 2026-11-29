import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69969

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [10, 13]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69969

open PEqualNP.Outside.L_meta_69969 in
theorem PEqualNP.Outside.L_meta_69969 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668640 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
