import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66556

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [14, 6]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [23, 9]⟩,
    ⟨GateOp.or, [24, 10]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_66556

open PEqualNP.Outside.L_meta_66556 in
theorem PEqualNP.Outside.L_meta_66556 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64722237586 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
