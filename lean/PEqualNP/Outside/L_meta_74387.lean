import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74387

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [18, 14]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.or, [20, 4]⟩], 21⟩

end PEqualNP.Outside.L_meta_74387

open PEqualNP.Outside.L_meta_74387 in
theorem PEqualNP.Outside.L_meta_74387 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873633 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
