import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70335

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [10, 5]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [11, 16]⟩,
    ⟨GateOp.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_70335

open PEqualNP.Outside.L_meta_70335 in
theorem PEqualNP.Outside.L_meta_70335 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15796257 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
