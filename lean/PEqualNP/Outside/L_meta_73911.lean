import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73911

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [15, 6]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [18, 2]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [13, 17]⟩,
    ⟨GateOp.or, [22, 21]⟩], 23⟩

end PEqualNP.Outside.L_meta_73911

open PEqualNP.Outside.L_meta_73911 in
theorem PEqualNP.Outside.L_meta_73911 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755622 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
