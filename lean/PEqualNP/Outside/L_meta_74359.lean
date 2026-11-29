import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74359

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [11, 7]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [15, 14]⟩,
    ⟨GateOp.and, [17, 13]⟩,
    ⟨GateOp.or, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_74359

open PEqualNP.Outside.L_meta_74359 in
theorem PEqualNP.Outside.L_meta_74359 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32805985 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
