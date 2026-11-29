import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73919

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.and, [10, 9]⟩,
    ⟨GateOp.or, [5, 16]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩], 23⟩

end PEqualNP.Outside.L_meta_73919

open PEqualNP.Outside.L_meta_73919 in
theorem PEqualNP.Outside.L_meta_73919 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755627 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
