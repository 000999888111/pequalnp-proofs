import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73971

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.and, [3, 15]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩], 23⟩

end PEqualNP.Outside.L_meta_73971

open PEqualNP.Outside.L_meta_73971 in
theorem PEqualNP.Outside.L_meta_73971 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25841135 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
