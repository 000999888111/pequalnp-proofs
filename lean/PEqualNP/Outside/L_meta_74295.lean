import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74295

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.and, [4, 17]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_74295

open PEqualNP.Outside.L_meta_74295 in
theorem PEqualNP.Outside.L_meta_74295 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29089263 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
