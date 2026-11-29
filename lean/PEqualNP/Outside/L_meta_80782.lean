import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80782

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [4, 14]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.or, [12, 20]⟩,
    ⟨GateOp.or, [18, 17]⟩,
    ⟨GateOp.and, [15, 22]⟩,
    ⟨GateOp.or, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_80782

open PEqualNP.Outside.L_meta_80782 in
theorem PEqualNP.Outside.L_meta_80782 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17921982593 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
