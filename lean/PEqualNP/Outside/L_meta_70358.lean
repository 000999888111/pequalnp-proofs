import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70358

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [7, 14]⟩,
    ⟨GateOp.and, [15, 13]⟩,
    ⟨GateOp.or, [5, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70358

open PEqualNP.Outside.L_meta_70358 in
theorem PEqualNP.Outside.L_meta_70358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895649 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
