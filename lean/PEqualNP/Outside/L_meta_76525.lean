import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76525

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [0, 21]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 23]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩,
    ⟨GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_76525

open PEqualNP.Outside.L_meta_76525 in
theorem PEqualNP.Outside.L_meta_76525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
