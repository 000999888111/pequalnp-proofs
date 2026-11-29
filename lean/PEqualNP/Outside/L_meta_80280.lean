import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80280

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [1, 15]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [18, 16]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.or, [21, 12]⟩,
    ⟨GateOp.or, [22, 16]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [24, 14]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.and, [26, 23]⟩,
    ⟨GateOp.and, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80280

open PEqualNP.Outside.L_meta_80280 in
theorem PEqualNP.Outside.L_meta_80280 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64694068495 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
