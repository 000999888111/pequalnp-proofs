import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66192

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_66192

open PEqualNP.Outside.L_meta_66192 in
theorem PEqualNP.Outside.L_meta_66192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15618617750 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
