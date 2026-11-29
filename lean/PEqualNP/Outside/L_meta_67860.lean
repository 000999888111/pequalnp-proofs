import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67860

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [15, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.or, [17, 4]⟩,
    ⟨GateOp.and, [18, 7]⟩,
    ⟨GateOp.and, [16, 8]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [21, 1]⟩,
    ⟨GateOp.or, [22, 2]⟩,
    ⟨GateOp.and, [23, 9]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.and, [26, 11]⟩,
    ⟨GateOp.or, [14, 19]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 24]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_67860

open PEqualNP.Outside.L_meta_67860 in
theorem PEqualNP.Outside.L_meta_67860 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40983389161 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
