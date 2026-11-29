import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69358

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [21, 10]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [26, 18]⟩,
    ⟨GateOp.or, [27, 20]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_69358

open PEqualNP.Outside.L_meta_69358 in
theorem PEqualNP.Outside.L_meta_69358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32015700456 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
