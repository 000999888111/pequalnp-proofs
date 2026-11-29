import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74329

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74329

open PEqualNP.Outside.L_meta_74329 in
theorem PEqualNP.Outside.L_meta_74329 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672865 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
