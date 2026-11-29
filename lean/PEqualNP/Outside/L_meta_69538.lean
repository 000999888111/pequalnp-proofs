import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69538

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.or, [13, 0]⟩,
    ⟨GateOp.or, [15, 3]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [20, 4]⟩,
    ⟨GateOp.and, [21, 11]⟩,
    ⟨GateOp.or, [14, 18]⟩,
    ⟨GateOp.or, [23, 19]⟩,
    ⟨GateOp.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_69538

open PEqualNP.Outside.L_meta_69538 in
theorem PEqualNP.Outside.L_meta_69538 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66392807444 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
