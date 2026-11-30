import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80838

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.and, [18, 20]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [23, 8]⟩,
    ⟨GateOp.and, [22, 24]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [3, 26]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 27]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80838

open PEqualNP.Outside.L_meta_80838 in
theorem PEqualNP.Outside.L_meta_80838 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59692987643 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
