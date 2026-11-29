import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80094

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [14, 17]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [19, 2]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [23, 4]⟩,
    ⟨GateOp.and, [24, 7]⟩,
    ⟨GateOp.or, [18, 22]⟩,
    ⟨GateOp.or, [26, 25]⟩], 27⟩

end PEqualNP.Outside.L_meta_80094

open PEqualNP.Outside.L_meta_80094 in
theorem PEqualNP.Outside.L_meta_80094 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66622314878 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
