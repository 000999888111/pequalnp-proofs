import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69286

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [5, 17]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.or, [19, 5]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_69286

open PEqualNP.Outside.L_meta_69286 in
theorem PEqualNP.Outside.L_meta_69286 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30610340395 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
