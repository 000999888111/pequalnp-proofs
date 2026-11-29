import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68144

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [0, 21]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_68144

open PEqualNP.Outside.L_meta_68144 in
theorem PEqualNP.Outside.L_meta_68144 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34537717653 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
