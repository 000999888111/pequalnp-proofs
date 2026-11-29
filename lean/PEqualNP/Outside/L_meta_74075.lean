import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74075

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_74075

open PEqualNP.Outside.L_meta_74075 in
theorem PEqualNP.Outside.L_meta_74075 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955375 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
