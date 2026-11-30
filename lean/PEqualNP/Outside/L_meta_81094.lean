import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81094

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [18, 1]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [19, 4]⟩,
    ⟨GateOp.or, [23, 5]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81094

open PEqualNP.Outside.L_meta_81094 in
theorem PEqualNP.Outside.L_meta_81094 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28753272631 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
