import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80044

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [24, 25]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80044

open PEqualNP.Outside.L_meta_80044 in
theorem PEqualNP.Outside.L_meta_80044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46912350577 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
