import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69452

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [13, 7]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [0, 20]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_69452

open PEqualNP.Outside.L_meta_69452 in
theorem PEqualNP.Outside.L_meta_69452 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33433909537 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
