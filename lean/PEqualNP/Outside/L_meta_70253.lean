import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70253

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.and, [12, 14]⟩,
    ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70253

open PEqualNP.Outside.L_meta_70253 in
theorem PEqualNP.Outside.L_meta_70253 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11902176 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
