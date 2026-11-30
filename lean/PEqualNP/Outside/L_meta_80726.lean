import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80726

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [22, 3]⟩,
    ⟨GateOp.and, [23, 9]⟩,
    ⟨GateOp.and, [19, 10]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80726

open PEqualNP.Outside.L_meta_80726 in
theorem PEqualNP.Outside.L_meta_80726 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57616494347 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
