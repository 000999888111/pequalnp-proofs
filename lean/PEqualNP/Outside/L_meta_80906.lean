import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80906

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_80906

open PEqualNP.Outside.L_meta_80906 in
theorem PEqualNP.Outside.L_meta_80906 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18689634688 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
