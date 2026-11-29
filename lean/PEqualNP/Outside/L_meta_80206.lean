import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80206

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [21, 17]⟩,
    ⟨GateOp.or, [22, 18]⟩,
    ⟨GateOp.or, [23, 19]⟩,
    ⟨GateOp.or, [24, 20]⟩], 25⟩

end PEqualNP.Outside.L_meta_80206

open PEqualNP.Outside.L_meta_80206 in
theorem PEqualNP.Outside.L_meta_80206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4538360193 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
