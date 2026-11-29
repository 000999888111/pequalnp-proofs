import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70370

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.or, [19, 15]⟩,
    ⟨GateOp.or, [20, 17]⟩], 21⟩

end PEqualNP.Outside.L_meta_70370

open PEqualNP.Outside.L_meta_70370 in
theorem PEqualNP.Outside.L_meta_70370 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961153 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
