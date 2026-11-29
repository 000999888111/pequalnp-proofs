import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69965

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [16, 13]⟩,
    ⟨GateOp.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69965

open PEqualNP.Outside.L_meta_69965 in
theorem PEqualNP.Outside.L_meta_69965 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640131 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
