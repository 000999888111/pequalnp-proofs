import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80710

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [18, 1]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [19, 21]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [23, 2]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [24, 25]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [27, 28]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [30, 26]⟩,
    ⟨GateOp.or, [31, 29]⟩], 32⟩

end PEqualNP.Outside.L_meta_80710

open PEqualNP.Outside.L_meta_80710 in
theorem PEqualNP.Outside.L_meta_80710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34011527101 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
