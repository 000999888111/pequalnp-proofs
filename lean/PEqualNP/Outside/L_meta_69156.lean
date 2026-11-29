import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69156

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [20, 4]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_69156

open PEqualNP.Outside.L_meta_69156 in
theorem PEqualNP.Outside.L_meta_69156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13900054070 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
