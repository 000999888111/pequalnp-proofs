import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79976

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.or, [2, 11]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [18, 16]⟩,
    ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.or, [0, 20]⟩,
    ⟨GateOp.and, [13, 17]⟩,
    ⟨GateOp.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_79976

open PEqualNP.Outside.L_meta_79976 in
theorem PEqualNP.Outside.L_meta_79976 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39206523199 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
