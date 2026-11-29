import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70215

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [12, 10]⟩,
    ⟨GateOp.or, [12, 4]⟩,
    ⟨GateOp.and, [11, 14]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_70215

open PEqualNP.Outside.L_meta_70215 in
theorem PEqualNP.Outside.L_meta_70215 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803779 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
