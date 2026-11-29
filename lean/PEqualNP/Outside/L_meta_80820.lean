import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80820

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [1, 22]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80820

open PEqualNP.Outside.L_meta_80820 in
theorem PEqualNP.Outside.L_meta_80820 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27980730139 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
