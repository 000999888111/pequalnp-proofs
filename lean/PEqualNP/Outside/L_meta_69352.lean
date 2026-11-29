import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69352

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [2, 16]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [21, 7]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_69352

open PEqualNP.Outside.L_meta_69352 in
theorem PEqualNP.Outside.L_meta_69352 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8300241409 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
