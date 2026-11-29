import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80460

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [0, 14]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.or, [24, 19]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_80460

open PEqualNP.Outside.L_meta_80460 in
theorem PEqualNP.Outside.L_meta_80460 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66124804159 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
