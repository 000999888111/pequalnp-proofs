import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74133

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [17, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [23, 16]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_74133

open PEqualNP.Outside.L_meta_74133 in
theorem PEqualNP.Outside.L_meta_74133 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983819 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
