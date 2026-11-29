import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67152

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [17, 20]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_67152

open PEqualNP.Outside.L_meta_67152 in
theorem PEqualNP.Outside.L_meta_67152 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63568392587 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
