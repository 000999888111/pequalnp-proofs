import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80216

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [23, 18]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_80216

open PEqualNP.Outside.L_meta_80216 in
theorem PEqualNP.Outside.L_meta_80216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24063771726 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
