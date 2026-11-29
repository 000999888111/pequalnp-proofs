import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68236

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [17, 13]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.or, [23, 21]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_68236

open PEqualNP.Outside.L_meta_68236 in
theorem PEqualNP.Outside.L_meta_68236 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7365336297 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
