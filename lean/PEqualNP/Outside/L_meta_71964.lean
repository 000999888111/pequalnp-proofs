import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71964

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.and, [11, 9]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_71964

open PEqualNP.Outside.L_meta_71964 in
theorem PEqualNP.Outside.L_meta_71964 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561391 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
