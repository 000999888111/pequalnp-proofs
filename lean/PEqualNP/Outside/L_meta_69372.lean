import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69372

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_69372

open PEqualNP.Outside.L_meta_69372 in
theorem PEqualNP.Outside.L_meta_69372 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29863667170 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
