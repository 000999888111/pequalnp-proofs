import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66314

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [19, 11]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_66314

open PEqualNP.Outside.L_meta_66314 in
theorem PEqualNP.Outside.L_meta_66314 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34705856096 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
