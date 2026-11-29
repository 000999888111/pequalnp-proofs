import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69258

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [17, 9]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.or, [13, 6]⟩,
    ⟨GateOp.and, [3, 21]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.and, [4, 23]⟩,
    ⟨GateOp.or, [23, 10]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 22]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69258

open PEqualNP.Outside.L_meta_69258 in
theorem PEqualNP.Outside.L_meta_69258 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55354300054 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
