import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80054

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [18, 4]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [19, 21]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [25, 7]⟩,
    ⟨GateOp.and, [24, 26]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [29, 27]⟩,
    ⟨GateOp.or, [30, 28]⟩], 31⟩

end PEqualNP.Outside.L_meta_80054

open PEqualNP.Outside.L_meta_80054 in
theorem PEqualNP.Outside.L_meta_80054 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68492803535 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
