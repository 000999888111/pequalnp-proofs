import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69662

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [21, 11]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [26, 8]⟩,
    ⟨GateOp.and, [5, 27]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [29, 19]⟩,
    ⟨GateOp.or, [30, 23]⟩,
    ⟨GateOp.or, [31, 25]⟩,
    ⟨GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_69662

open PEqualNP.Outside.L_meta_69662 in
theorem PEqualNP.Outside.L_meta_69662 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14956653912 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
