import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80378

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 10]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [2, 19]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [19, 6]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80378

open PEqualNP.Outside.L_meta_80378 in
theorem PEqualNP.Outside.L_meta_80378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59748084336 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
