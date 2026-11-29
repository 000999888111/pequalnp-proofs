import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68348

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [20, 6]⟩,
    ⟨GateOp.or, [22, 10]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [25, 9]⟩,
    ⟨GateOp.or, [26, 10]⟩,
    ⟨GateOp.and, [4, 27]⟩,
    ⟨GateOp.or, [26, 6]⟩,
    ⟨GateOp.and, [5, 29]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [31, 21]⟩,
    ⟨GateOp.or, [32, 24]⟩,
    ⟨GateOp.or, [33, 28]⟩,
    ⟨GateOp.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_68348

open PEqualNP.Outside.L_meta_68348 in
theorem PEqualNP.Outside.L_meta_68348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49333199353 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
