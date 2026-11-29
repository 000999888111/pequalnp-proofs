import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81168

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_81168

open PEqualNP.Outside.L_meta_81168 in
theorem PEqualNP.Outside.L_meta_81168 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23156999392 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
