import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67870

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [15, 9]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.and, [18, 10]⟩,
    ⟨GateOp.or, [17, 1]⟩,
    ⟨GateOp.and, [20, 11]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [22, 14]⟩,
    ⟨GateOp.or, [23, 16]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_67870

open PEqualNP.Outside.L_meta_67870 in
theorem PEqualNP.Outside.L_meta_67870 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53795825803 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
