import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74730

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 4] }, { op := GateOp.and, inputs := [6, 10] }, { op := GateOp.or, inputs := [0, 4] }, { op := GateOp.and, inputs := [7, 12] }, { op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [3, 14] }, { op := GateOp.and, inputs := [8, 15] }, { op := GateOp.or, inputs := [2, 14] }, { op := GateOp.and, inputs := [9, 17] }, { op := GateOp.or, inputs := [11, 13] }, { op := GateOp.or, inputs := [16, 19] }, { op := GateOp.or, inputs := [18, 20] }, { op := GateOp.not, inputs := [21] }],
    output := 22 }

end PEqualNP.Outside.L_meta_74730

theorem PEqualNP.Outside.L_meta_74730 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983587 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74730.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_74730.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
