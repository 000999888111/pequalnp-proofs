import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74932

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 2] }, { op := GateOp.and, inputs := [6, 10] }, { op := GateOp.or, inputs := [2, 4] }, { op := GateOp.and, inputs := [7, 12] }, { op := GateOp.or, inputs := [2, 3] }, { op := GateOp.and, inputs := [8, 14] }, { op := GateOp.or, inputs := [0, 1] }, { op := GateOp.and, inputs := [9, 16] }, { op := GateOp.or, inputs := [11, 13] }, { op := GateOp.or, inputs := [15, 18] }, { op := GateOp.or, inputs := [17, 19] }, { op := GateOp.not, inputs := [20] }],
    output := 21 }

end PEqualNP.Outside.L_meta_74932

theorem PEqualNP.Outside.L_meta_74932 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29083117 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74932.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_74932.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
