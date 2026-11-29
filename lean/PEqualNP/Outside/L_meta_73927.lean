import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73927

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [11, 3]⟩,
    ⟨GateOp.and, [12, 6]⟩,
    ⟨GateOp.and, [11, 7]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [15, 8]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [17, 9]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [19, 14]⟩,
    ⟨GateOp.or, [20, 16]⟩,
    ⟨GateOp.or, [21, 18]⟩], 22⟩

end PEqualNP.Outside.L_meta_73927

open PEqualNP.Outside.L_meta_73927 in
theorem PEqualNP.Outside.L_meta_73927 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755681 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
