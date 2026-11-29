import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66380

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.and, [5, 13]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_66380

open PEqualNP.Outside.L_meta_66380 in
theorem PEqualNP.Outside.L_meta_66380 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38604819815 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
