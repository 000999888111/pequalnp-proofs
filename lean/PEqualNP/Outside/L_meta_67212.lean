import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67212

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [24, 6]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_67212

open PEqualNP.Outside.L_meta_67212 in
theorem PEqualNP.Outside.L_meta_67212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28912964386 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
