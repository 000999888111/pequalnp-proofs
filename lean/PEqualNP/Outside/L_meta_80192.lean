import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80192

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.and, [2, 22]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80192

open PEqualNP.Outside.L_meta_80192 in
theorem PEqualNP.Outside.L_meta_80192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11968424409 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
