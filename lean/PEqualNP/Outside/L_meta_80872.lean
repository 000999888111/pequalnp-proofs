import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80872

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.or, [16, 7]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.and, [14, 19]⟩,
    ⟨GateOp.or, [11, 18]⟩,
    ⟨GateOp.and, [17, 21]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_80872

open PEqualNP.Outside.L_meta_80872 in
theorem PEqualNP.Outside.L_meta_80872 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8264911623 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
