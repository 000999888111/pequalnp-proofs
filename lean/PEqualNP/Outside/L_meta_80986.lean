import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80986

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [23, 10]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.or, [26, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80986

open PEqualNP.Outside.L_meta_80986 in
theorem PEqualNP.Outside.L_meta_80986 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59487545376 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
