import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66750

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [18, 6]⟩,
    ⟨GateOp.or, [22, 7]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [5, 27]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [29, 21]⟩,
    ⟨GateOp.or, [30, 24]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_66750

open PEqualNP.Outside.L_meta_66750 in
theorem PEqualNP.Outside.L_meta_66750 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53043252371 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
