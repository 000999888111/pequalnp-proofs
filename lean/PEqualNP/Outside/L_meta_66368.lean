import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66368

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [21, 11]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_66368

open PEqualNP.Outside.L_meta_66368 in
theorem PEqualNP.Outside.L_meta_66368 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16899229195 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
