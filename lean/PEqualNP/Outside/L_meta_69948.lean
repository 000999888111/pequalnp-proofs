import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69948

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [15, 14]⟩,
    ⟨GateOp.and, [16, 4]⟩,
    ⟨GateOp.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_69948

open PEqualNP.Outside.L_meta_69948 in
theorem PEqualNP.Outside.L_meta_69948 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9639008 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
