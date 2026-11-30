import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80894

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [1, 15]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [17, 5]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.and, [12, 19]⟩,
    ⟨GateOp.or, [11, 18]⟩,
    ⟨GateOp.and, [16, 21]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_80894

open PEqualNP.Outside.L_meta_80894 in
theorem PEqualNP.Outside.L_meta_80894 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5452811793 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
