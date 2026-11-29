import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70285

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [13, 11]⟩,
    ⟨GateOp.or, [17, 15]⟩,
    ⟨GateOp.and, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70285

open PEqualNP.Outside.L_meta_70285 in
theorem PEqualNP.Outside.L_meta_70285 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951780 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
