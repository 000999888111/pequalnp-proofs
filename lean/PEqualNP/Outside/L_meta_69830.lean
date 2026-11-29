import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69830

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [15, 14]⟩,
    ⟨GateOp.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_69830

open PEqualNP.Outside.L_meta_69830 in
theorem PEqualNP.Outside.L_meta_69830 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7576641 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
