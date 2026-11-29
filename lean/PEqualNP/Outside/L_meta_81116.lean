import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81116

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.or, [13, 1]⟩,
    ⟨GateOp.and, [20, 10]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_81116

open PEqualNP.Outside.L_meta_81116 in
theorem PEqualNP.Outside.L_meta_81116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5143520265 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
