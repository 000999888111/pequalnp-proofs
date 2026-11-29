import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81064

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [19, 21]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [23, 11]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_81064

open PEqualNP.Outside.L_meta_81064 in
theorem PEqualNP.Outside.L_meta_81064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50254769690 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
