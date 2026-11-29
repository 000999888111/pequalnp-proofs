import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70304

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [12, 10]⟩,
    ⟨GateOp.or, [14, 5]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [16, 13]⟩,
    ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70304

open PEqualNP.Outside.L_meta_70304 in
theorem PEqualNP.Outside.L_meta_70304 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999201 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
