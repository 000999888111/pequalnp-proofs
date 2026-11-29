import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76544

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.or, [20, 4]⟩,
    ⟨GateOp.and, [21, 10]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [25, 8]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_76544

open PEqualNP.Outside.L_meta_76544 in
theorem PEqualNP.Outside.L_meta_76544 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58914823484 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
