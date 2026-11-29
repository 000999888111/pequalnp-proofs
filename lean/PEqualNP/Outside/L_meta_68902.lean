import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68902

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [12, 4] }, { op := GateOp.or, inputs := [9, 10] }, { op := GateOp.and, inputs := [13, 14] }, { op := GateOp.or, inputs := [4, 5] }, { op := GateOp.or, inputs := [8, 10] }, { op := GateOp.or, inputs := [17, 11] }, { op := GateOp.and, inputs := [16, 18] }, { op := GateOp.or, inputs := [16, 1] }, { op := GateOp.or, inputs := [20, 2] }, { op := GateOp.and, inputs := [21, 11] }, { op := GateOp.or, inputs := [1, 5] }, { op := GateOp.and, inputs := [23, 6] }, { op := GateOp.or, inputs := [0, 4] }, { op := GateOp.and, inputs := [25, 7] }, { op := GateOp.and, inputs := [2, 8] }, { op := GateOp.or, inputs := [15, 19] }, { op := GateOp.or, inputs := [28, 22] }, { op := GateOp.or, inputs := [29, 24] }, { op := GateOp.or, inputs := [30, 26] }, { op := GateOp.or, inputs := [31, 27] }],
    output := 32 }

end PEqualNP.Outside.L_meta_68902

theorem PEqualNP.Outside.L_meta_68902 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57954945114 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68902.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_68902.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
