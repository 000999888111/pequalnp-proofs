import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80730

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [17, 20]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.and, [22, 24]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [27, 7]⟩,
    ⟨GateOp.and, [26, 28]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 29]⟩], 32⟩

end PEqualNP.Outside.L_meta_80730

open PEqualNP.Outside.L_meta_80730 in
theorem PEqualNP.Outside.L_meta_80730 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21318811119 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
