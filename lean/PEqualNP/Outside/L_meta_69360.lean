import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69360

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [18, 1]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [25, 17]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_69360

open PEqualNP.Outside.L_meta_69360 in
theorem PEqualNP.Outside.L_meta_69360 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60667756314 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
