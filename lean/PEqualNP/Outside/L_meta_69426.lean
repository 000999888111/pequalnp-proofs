import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69426

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_69426

open PEqualNP.Outside.L_meta_69426 in
theorem PEqualNP.Outside.L_meta_69426 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7520929157 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
