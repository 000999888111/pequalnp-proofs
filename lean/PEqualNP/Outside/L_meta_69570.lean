import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69570

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_69570

open PEqualNP.Outside.L_meta_69570 in
theorem PEqualNP.Outside.L_meta_69570 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1465080801 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
