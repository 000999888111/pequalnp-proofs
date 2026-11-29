import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80942

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [19, 3]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80942

open PEqualNP.Outside.L_meta_80942 in
theorem PEqualNP.Outside.L_meta_80942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46926927640 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
