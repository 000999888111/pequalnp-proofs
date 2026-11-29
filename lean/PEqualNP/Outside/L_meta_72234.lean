import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72234

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [14, 11]⟩,
    ⟨GateOp.or, [16, 13]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [18, 15]⟩,
    ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_72234

open PEqualNP.Outside.L_meta_72234 in
theorem PEqualNP.Outside.L_meta_72234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658337 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
