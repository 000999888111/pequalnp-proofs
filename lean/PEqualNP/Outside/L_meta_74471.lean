import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74471

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [11, 2]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [13, 12]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [18, 17]⟩,
    ⟨GateOp.or, [19, 4]⟩], 20⟩

end PEqualNP.Outside.L_meta_74471

open PEqualNP.Outside.L_meta_74471 in
theorem PEqualNP.Outside.L_meta_74471 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072291 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
