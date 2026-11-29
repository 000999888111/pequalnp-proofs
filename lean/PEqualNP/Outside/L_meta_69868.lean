import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69868

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [15, 10]⟩,
    ⟨GateOp.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_69868

open PEqualNP.Outside.L_meta_69868 in
theorem PEqualNP.Outside.L_meta_69868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8619041 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
