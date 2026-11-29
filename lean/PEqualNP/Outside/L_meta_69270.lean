import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69270

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [18, 5]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 19]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_69270

open PEqualNP.Outside.L_meta_69270 in
theorem PEqualNP.Outside.L_meta_69270 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29029423324 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
