import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63732

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [16, 8]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [19, 14]⟩,
    ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_63732

open PEqualNP.Outside.L_meta_63732 in
theorem PEqualNP.Outside.L_meta_63732 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228515 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
