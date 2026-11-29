import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69943

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [13, 10]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69943

open PEqualNP.Outside.L_meta_69943 in
theorem PEqualNP.Outside.L_meta_69943 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637984 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
