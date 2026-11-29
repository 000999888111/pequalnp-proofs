import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76215

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [0, 22]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [5, 24]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 26]⟩,
    ⟨GateOp.or, [32, 27]⟩], 33⟩

end PEqualNP.Outside.L_meta_76215

open PEqualNP.Outside.L_meta_76215 in
theorem PEqualNP.Outside.L_meta_76215 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25823145645 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
