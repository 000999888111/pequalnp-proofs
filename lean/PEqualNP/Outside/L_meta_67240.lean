import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67240

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [20, 11]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [23, 11]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 3]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_67240

open PEqualNP.Outside.L_meta_67240 in
theorem PEqualNP.Outside.L_meta_67240 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62142567964 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
