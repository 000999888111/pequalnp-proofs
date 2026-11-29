import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72420

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [20, 14]⟩,
    ⟨GateOp.or, [21, 17]⟩,
    ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_72420

open PEqualNP.Outside.L_meta_72420 in
theorem PEqualNP.Outside.L_meta_72420 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24613986 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
