import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68988

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [13, 18]⟩,
    ⟨GateOp.and, [14, 8]⟩,
    ⟨GateOp.and, [16, 10]⟩,
    ⟨GateOp.and, [17, 11]⟩,
    ⟨GateOp.or, [6, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_68988

open PEqualNP.Outside.L_meta_68988 in
theorem PEqualNP.Outside.L_meta_68988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19079763323 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
