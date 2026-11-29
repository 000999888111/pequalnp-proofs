import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80060

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [20, 11]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [23, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_80060

open PEqualNP.Outside.L_meta_80060 in
theorem PEqualNP.Outside.L_meta_80060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34654305379 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
