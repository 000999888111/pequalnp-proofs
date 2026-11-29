import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70332

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_70332

open PEqualNP.Outside.L_meta_70332 in
theorem PEqualNP.Outside.L_meta_70332 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15762464 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
