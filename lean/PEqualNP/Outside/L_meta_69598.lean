import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69598

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [20, 8]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [2, 23]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [4, 25]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_69598

open PEqualNP.Outside.L_meta_69598 in
theorem PEqualNP.Outside.L_meta_69598 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23567935861 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
