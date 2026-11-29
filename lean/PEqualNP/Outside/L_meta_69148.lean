import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69148

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [1, 18]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [23, 24]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 25]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_69148

open PEqualNP.Outside.L_meta_69148 in
theorem PEqualNP.Outside.L_meta_69148 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44697439565 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
