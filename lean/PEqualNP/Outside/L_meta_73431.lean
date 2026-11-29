import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73431

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [21, 14]⟩,
    ⟨GateOp.or, [22, 17]⟩,
    ⟨GateOp.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_73431

open PEqualNP.Outside.L_meta_73431 in
theorem PEqualNP.Outside.L_meta_73431 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618082 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
