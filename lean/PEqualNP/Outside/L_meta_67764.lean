import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67764

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [22, 1]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [25, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_67764

open PEqualNP.Outside.L_meta_67764 in
theorem PEqualNP.Outside.L_meta_67764 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28047064994 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
