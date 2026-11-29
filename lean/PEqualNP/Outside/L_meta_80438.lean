import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80438

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [23, 7]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80438

open PEqualNP.Outside.L_meta_80438 in
theorem PEqualNP.Outside.L_meta_80438 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58784467586 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
