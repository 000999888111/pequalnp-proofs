import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66730

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [22, 7]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_66730

open PEqualNP.Outside.L_meta_66730 in
theorem PEqualNP.Outside.L_meta_66730 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43675438942 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
