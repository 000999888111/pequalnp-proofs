import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80166

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.or, [16, 11]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80166

open PEqualNP.Outside.L_meta_80166 in
theorem PEqualNP.Outside.L_meta_80166 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1725149768 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
