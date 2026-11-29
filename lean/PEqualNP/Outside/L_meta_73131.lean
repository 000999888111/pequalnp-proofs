import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73131

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [18, 14]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.and, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_73131

open PEqualNP.Outside.L_meta_73131 in
theorem PEqualNP.Outside.L_meta_73131 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22660655 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
