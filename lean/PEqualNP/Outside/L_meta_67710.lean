import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67710

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.and, [17, 7]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.or, [19, 5]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [22, 5]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [23, 24]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.and, [26, 10]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_67710

open PEqualNP.Outside.L_meta_67710 in
theorem PEqualNP.Outside.L_meta_67710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48016200190 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
