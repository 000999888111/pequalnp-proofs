import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76332

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [19, 2]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [23, 8]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [25, 7]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76332

open PEqualNP.Outside.L_meta_76332 in
theorem PEqualNP.Outside.L_meta_76332 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42339586837 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
