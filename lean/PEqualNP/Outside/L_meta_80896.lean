import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80896

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [20, 7]⟩,
    ⟨GateOp.or, [21, 8]⟩,
    ⟨GateOp.and, [2, 22]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [3, 24]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80896

open PEqualNP.Outside.L_meta_80896 in
theorem PEqualNP.Outside.L_meta_80896 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61770888737 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
