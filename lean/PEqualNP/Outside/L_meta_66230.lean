import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66230

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.and, [18, 8]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [20, 3]⟩,
    ⟨GateOp.and, [21, 9]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.and, [23, 10]⟩,
    ⟨GateOp.or, [15, 4]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [27, 19]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_66230

open PEqualNP.Outside.L_meta_66230 in
theorem PEqualNP.Outside.L_meta_66230 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59818451494 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
