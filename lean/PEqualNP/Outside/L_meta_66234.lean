import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66234

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [21, 8]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [23, 9]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_66234

open PEqualNP.Outside.L_meta_66234 in
theorem PEqualNP.Outside.L_meta_66234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49138388279 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
