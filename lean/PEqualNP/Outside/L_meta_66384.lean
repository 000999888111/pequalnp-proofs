import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66384

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [25, 7]⟩,
    ⟨GateOp.and, [0, 26]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 27]⟩,
    ⟨GateOp.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_66384

open PEqualNP.Outside.L_meta_66384 in
theorem PEqualNP.Outside.L_meta_66384 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32530226379 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
