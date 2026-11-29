import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69946

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_69946

open PEqualNP.Outside.L_meta_69946 in
theorem PEqualNP.Outside.L_meta_69946 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637987 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
