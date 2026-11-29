import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69508

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.or, [22, 2]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_69508

open PEqualNP.Outside.L_meta_69508 in
theorem PEqualNP.Outside.L_meta_69508 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57080639320 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
