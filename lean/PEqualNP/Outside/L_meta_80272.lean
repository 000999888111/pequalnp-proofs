import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80272

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [20, 1]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [3, 25]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [27, 8]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 28]⟩,
    ⟨GateOp.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80272

open PEqualNP.Outside.L_meta_80272 in
theorem PEqualNP.Outside.L_meta_80272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29500087235 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
