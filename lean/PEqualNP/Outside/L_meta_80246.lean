import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80246

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.and, [19, 8]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.and, [24, 11]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80246

open PEqualNP.Outside.L_meta_80246 in
theorem PEqualNP.Outside.L_meta_80246 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34273286162 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
