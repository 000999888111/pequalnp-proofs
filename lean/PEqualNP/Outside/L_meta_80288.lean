import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80288

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.and, [15, 18]⟩,
    ⟨GateOp.or, [2, 19]⟩,
    ⟨GateOp.or, [11, 17]⟩,
    ⟨GateOp.and, [13, 21]⟩,
    ⟨GateOp.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_80288

open PEqualNP.Outside.L_meta_80288 in
theorem PEqualNP.Outside.L_meta_80288 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25899298824 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
