import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80840

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [17, 19]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [21, 3]⟩,
    ⟨GateOp.or, [22, 4]⟩,
    ⟨GateOp.and, [23, 9]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [26, 24]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80840

open PEqualNP.Outside.L_meta_80840 in
theorem PEqualNP.Outside.L_meta_80840 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9810208166 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
