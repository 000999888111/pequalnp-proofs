import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68536

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [9, 10] }, { op := GateOp.or, inputs := [1, 11] }, { op := GateOp.or, inputs := [4, 12] }, { op := GateOp.or, inputs := [5, 6] }, { op := GateOp.or, inputs := [11, 14] }, { op := GateOp.or, inputs := [4, 10] }, { op := GateOp.and, inputs := [3, 9] }, { op := GateOp.or, inputs := [13, 18] }, { op := GateOp.or, inputs := [0, 15] }, { op := GateOp.or, inputs := [0, 12] }, { op := GateOp.or, inputs := [7, 17] }, { op := GateOp.or, inputs := [5, 8] }, { op := GateOp.or, inputs := [8, 20] }, { op := GateOp.or, inputs := [2, 19] }, { op := GateOp.or, inputs := [1, 3] }, { op := GateOp.or, inputs := [16, 24] }, { op := GateOp.or, inputs := [14, 20] }, { op := GateOp.and, inputs := [22, 24] }, { op := GateOp.or, inputs := [26, 28] }, { op := GateOp.and, inputs := [25, 30] }, { op := GateOp.and, inputs := [27, 30] }, { op := GateOp.and, inputs := [21, 23] }, { op := GateOp.or, inputs := [31, 33] }, { op := GateOp.or, inputs := [29, 34] }, { op := GateOp.and, inputs := [32, 35] }],
    output := 36 }

end PEqualNP.Outside.L_meta_68536

theorem PEqualNP.Outside.L_meta_68536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62908374902 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68536.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_68536.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
