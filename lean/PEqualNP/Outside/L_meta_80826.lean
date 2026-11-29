import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80826

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [15, 5]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [22, 3]⟩,
    ⟨GateOp.or, [23, 4]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80826

open PEqualNP.Outside.L_meta_80826 in
theorem PEqualNP.Outside.L_meta_80826 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37171618296 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
