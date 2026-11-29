import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80594

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [1, 21]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80594

open PEqualNP.Outside.L_meta_80594 in
theorem PEqualNP.Outside.L_meta_80594 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3588722581 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
