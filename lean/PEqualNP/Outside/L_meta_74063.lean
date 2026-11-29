import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74063

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [23, 16]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_74063

open PEqualNP.Outside.L_meta_74063 in
theorem PEqualNP.Outside.L_meta_74063 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955235 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
