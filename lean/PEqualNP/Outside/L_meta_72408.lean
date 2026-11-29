import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72408

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [14, 4]⟩,
    ⟨GateOp.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_72408

open PEqualNP.Outside.L_meta_72408 in
theorem PEqualNP.Outside.L_meta_72408 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24609825 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
