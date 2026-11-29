import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66264

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [12, 16]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [1, 18]⟩,
    ⟨GateOp.or, [18, 9]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [17, 19]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_66264

open PEqualNP.Outside.L_meta_66264 in
theorem PEqualNP.Outside.L_meta_66264 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43519357181 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
