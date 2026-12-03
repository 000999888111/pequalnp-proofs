import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133928

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [17, 6]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [21, 16]⟩,
    ⟨GateOp.or, [22, 18]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_133928

open PEqualNP.Outside.L_meta_133928 in
theorem PEqualNP.Outside.L_meta_133928 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494758 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
