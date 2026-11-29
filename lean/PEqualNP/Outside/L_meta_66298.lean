import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66298

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [16, 18]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [20, 2]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [24, 9]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_66298

open PEqualNP.Outside.L_meta_66298 in
theorem PEqualNP.Outside.L_meta_66298 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45543029681 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
