import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124640

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.and, [11, 16]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_124640

open PEqualNP.Outside.L_meta_124640 in
theorem PEqualNP.Outside.L_meta_124640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494764 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
