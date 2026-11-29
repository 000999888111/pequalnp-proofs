import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80268

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 5]⟩], 24⟩

end PEqualNP.Outside.L_meta_80268

open PEqualNP.Outside.L_meta_80268 in
theorem PEqualNP.Outside.L_meta_80268 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67716441984 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
