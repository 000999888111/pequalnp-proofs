import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69544

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [24, 2]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_69544

open PEqualNP.Outside.L_meta_69544 in
theorem PEqualNP.Outside.L_meta_69544 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17730633263 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
