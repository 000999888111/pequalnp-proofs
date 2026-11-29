import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69304

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [16, 2]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [20, 6]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_69304

open PEqualNP.Outside.L_meta_69304 in
theorem PEqualNP.Outside.L_meta_69304 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1215018550 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
