import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66246

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [14, 2]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [19, 4]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_66246

open PEqualNP.Outside.L_meta_66246 in
theorem PEqualNP.Outside.L_meta_66246 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50085821580 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
