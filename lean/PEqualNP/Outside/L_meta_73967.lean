import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73967

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

end PEqualNP.Outside.L_meta_73967

open PEqualNP.Outside.L_meta_73967 in
theorem PEqualNP.Outside.L_meta_73967 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25841101 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
