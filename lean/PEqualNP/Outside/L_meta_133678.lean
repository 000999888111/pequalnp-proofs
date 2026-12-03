import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133678

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [10, 9]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [15, 14]⟩,
    ⟨GateOp.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_133678

open PEqualNP.Outside.L_meta_133678 in
theorem PEqualNP.Outside.L_meta_133678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497889 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
