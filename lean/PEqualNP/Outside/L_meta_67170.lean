import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67170

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [4, 13]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [17, 16]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.and, [19, 15]⟩,
    ⟨GateOp.and, [10, 3]⟩,
    ⟨GateOp.and, [20, 18]⟩,
    ⟨GateOp.or, [2, 20]⟩,
    ⟨GateOp.or, [21, 18]⟩,
    ⟨GateOp.or, [13, 21]⟩,
    ⟨GateOp.or, [24, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_67170

open PEqualNP.Outside.L_meta_67170 in
theorem PEqualNP.Outside.L_meta_67170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11832392101 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
