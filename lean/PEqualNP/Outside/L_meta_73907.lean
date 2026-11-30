import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73907

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [10, 3]⟩,
    ⟨GateOp.and, [11, 6]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.and, [13, 7]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [19, 14]⟩,
    ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 18]⟩], 22⟩

end PEqualNP.Outside.L_meta_73907

open PEqualNP.Outside.L_meta_73907 in
theorem PEqualNP.Outside.L_meta_73907 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755617 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
