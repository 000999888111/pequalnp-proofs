import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79988

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [13, 3]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [17, 3]⟩,
    ⟨GateOp.and, [18, 7]⟩,
    ⟨GateOp.or, [14, 1]⟩,
    ⟨GateOp.and, [20, 8]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [22, 9]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [24, 10]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [15, 19]⟩,
    ⟨GateOp.or, [27, 21]⟩,
    ⟨GateOp.or, [28, 23]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_79988

open PEqualNP.Outside.L_meta_79988 in
theorem PEqualNP.Outside.L_meta_79988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22986805655 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
