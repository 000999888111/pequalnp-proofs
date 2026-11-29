import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66644

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.and, [13, 12]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [18, 17]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [19, 21]⟩,
    ⟨GateOp.or, [22, 7]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [24, 23]⟩], 25⟩

end PEqualNP.Outside.L_meta_66644

open PEqualNP.Outside.L_meta_66644 in
theorem PEqualNP.Outside.L_meta_66644 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54818153346 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
