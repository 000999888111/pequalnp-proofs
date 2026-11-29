import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70164

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [16, 14]⟩,
    ⟨GateOp.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70164

open PEqualNP.Outside.L_meta_70164 in
theorem PEqualNP.Outside.L_meta_70164 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767939 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
