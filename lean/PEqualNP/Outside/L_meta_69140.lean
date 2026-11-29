import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69140

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [18, 11]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.and, [4, 10]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_69140

open PEqualNP.Outside.L_meta_69140 in
theorem PEqualNP.Outside.L_meta_69140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3503695377 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
