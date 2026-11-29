import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74265

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [18, 6]⟩,
    ⟨GateOp.or, [19, 7]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_74265

open PEqualNP.Outside.L_meta_74265 in
theorem PEqualNP.Outside.L_meta_74265 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081037 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
