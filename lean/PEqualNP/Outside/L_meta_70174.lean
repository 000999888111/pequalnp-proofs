import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70174

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [11, 5]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.and, [6, 10]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70174

open PEqualNP.Outside.L_meta_70174 in
theorem PEqualNP.Outside.L_meta_70174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768931 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
