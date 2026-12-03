import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133676

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.and, [6, 12]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [15, 11]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_133676

open PEqualNP.Outside.L_meta_133676 in
theorem PEqualNP.Outside.L_meta_133676 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495853 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
