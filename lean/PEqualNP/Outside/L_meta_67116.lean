import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67116

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.or, [26, 10]⟩,
    ⟨GateOp.and, [5, 27]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [29, 20]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 25]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_67116

open PEqualNP.Outside.L_meta_67116 in
theorem PEqualNP.Outside.L_meta_67116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55528297950 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
