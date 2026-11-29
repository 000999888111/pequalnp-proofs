import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80718

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [14, 13]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [16, 12]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [15, 7]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.and, [18, 9]⟩,
    ⟨GateOp.and, [13, 10]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80718

open PEqualNP.Outside.L_meta_80718 in
theorem PEqualNP.Outside.L_meta_80718 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47866149274 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
