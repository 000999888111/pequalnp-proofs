import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74537

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [16, 6]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [19, 15]⟩,
    ⟨GateOp.or, [20, 18]⟩,
    ⟨GateOp.or, [21, 4]⟩], 22⟩

end PEqualNP.Outside.L_meta_74537

open PEqualNP.Outside.L_meta_74537 in
theorem PEqualNP.Outside.L_meta_74537 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144037 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
