import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69276

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [19, 8]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [18, 21]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [24, 9]⟩,
    ⟨GateOp.and, [23, 25]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.or, [28, 26]⟩,
    ⟨GateOp.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_69276

open PEqualNP.Outside.L_meta_69276 in
theorem PEqualNP.Outside.L_meta_69276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14436261229 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
