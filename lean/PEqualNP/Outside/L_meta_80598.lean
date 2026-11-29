import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80598

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [18, 22]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [24, 9]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [27, 17]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80598

open PEqualNP.Outside.L_meta_80598 in
theorem PEqualNP.Outside.L_meta_80598 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34032560770 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
