import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69378

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [24, 10]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69378

open PEqualNP.Outside.L_meta_69378 in
theorem PEqualNP.Outside.L_meta_69378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60426538418 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
