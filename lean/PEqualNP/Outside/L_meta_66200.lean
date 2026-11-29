import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66200

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [16, 7]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.or, [19, 5]⟩,
    ⟨GateOp.and, [20, 9]⟩,
    ⟨GateOp.or, [16, 4]⟩,
    ⟨GateOp.and, [22, 11]⟩,
    ⟨GateOp.or, [15, 17]⟩,
    ⟨GateOp.or, [24, 18]⟩,
    ⟨GateOp.or, [25, 21]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_66200

open PEqualNP.Outside.L_meta_66200 in
theorem PEqualNP.Outside.L_meta_66200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9622501192 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
