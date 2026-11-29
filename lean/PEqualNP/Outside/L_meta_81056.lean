import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81056

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [17, 2]⟩,
    ⟨GateOp.or, [22, 5]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 9]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_81056

open PEqualNP.Outside.L_meta_81056 in
theorem PEqualNP.Outside.L_meta_81056 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48020036462 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
