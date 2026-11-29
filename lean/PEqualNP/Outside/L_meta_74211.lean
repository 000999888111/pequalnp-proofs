import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74211

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_74211

open PEqualNP.Outside.L_meta_74211 in
theorem PEqualNP.Outside.L_meta_74211 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106217 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
