import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69196

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [24, 9]⟩,
    ⟨GateOp.and, [23, 25]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 26]⟩,
    ⟨GateOp.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_69196

open PEqualNP.Outside.L_meta_69196 in
theorem PEqualNP.Outside.L_meta_69196 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45933573062 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
