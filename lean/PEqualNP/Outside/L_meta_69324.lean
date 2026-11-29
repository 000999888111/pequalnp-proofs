import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69324

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.or, [24, 4]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_69324

open PEqualNP.Outside.L_meta_69324 in
theorem PEqualNP.Outside.L_meta_69324 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44700499231 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
