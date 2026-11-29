import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69168

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [3, 20]⟩,
    ⟨GateOp.or, [20, 10]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [24, 8]⟩,
    ⟨GateOp.and, [5, 25]⟩,
    ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [27, 19]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_69168

open PEqualNP.Outside.L_meta_69168 in
theorem PEqualNP.Outside.L_meta_69168 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23942085456 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
