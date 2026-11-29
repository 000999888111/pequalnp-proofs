import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73737

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.and, [13, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [5, 15]⟩,
    ⟨GateOp.or, [18, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_73737

open PEqualNP.Outside.L_meta_73737 in
theorem PEqualNP.Outside.L_meta_73737 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624423 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
