import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66276

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [16, 9]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [22, 18]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_66276

open PEqualNP.Outside.L_meta_66276 in
theorem PEqualNP.Outside.L_meta_66276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34879686225 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
