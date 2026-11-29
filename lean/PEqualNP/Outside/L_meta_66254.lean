import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66254

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [5, 20]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [22, 16]⟩,
    ⟨GateOp.or, [23, 18]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_66254

open PEqualNP.Outside.L_meta_66254 in
theorem PEqualNP.Outside.L_meta_66254 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57966852611 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
