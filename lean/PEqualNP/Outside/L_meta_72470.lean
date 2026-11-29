import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72470

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.and, [8, 13]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_72470

open PEqualNP.Outside.L_meta_72470 in
theorem PEqualNP.Outside.L_meta_72470 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618279 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
