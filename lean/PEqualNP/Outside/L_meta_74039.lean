import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74039

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [11, 6]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.and, [15, 9]⟩,
    ⟨GateOp.or, [5, 16]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_74039

open PEqualNP.Outside.L_meta_74039 in
theorem PEqualNP.Outside.L_meta_74039 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922471 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
