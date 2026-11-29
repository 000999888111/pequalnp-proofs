import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67452

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 7] }, { op := GateOp.or, inputs := [6, 10] }, { op := GateOp.or, inputs := [3, 13] }, { op := GateOp.and, inputs := [5, 13] }, { op := GateOp.or, inputs := [3, 15] }, { op := GateOp.or, inputs := [11, 14] }, { op := GateOp.or, inputs := [12, 14] }, { op := GateOp.or, inputs := [9, 18] }, { op := GateOp.or, inputs := [4, 19] }, { op := GateOp.and, inputs := [9, 18] }, { op := GateOp.or, inputs := [0, 8] }, { op := GateOp.or, inputs := [11, 21] }, { op := GateOp.or, inputs := [5, 17] }, { op := GateOp.or, inputs := [12, 22] }, { op := GateOp.and, inputs := [24, 25] }, { op := GateOp.or, inputs := [2, 26] }, { op := GateOp.and, inputs := [6, 16] }, { op := GateOp.or, inputs := [27, 28] }, { op := GateOp.or, inputs := [23, 29] }, { op := GateOp.and, inputs := [20, 30] }, { op := GateOp.or, inputs := [8, 31] }, { op := GateOp.or, inputs := [0, 31] }, { op := GateOp.and, inputs := [32, 33] }],
    output := 34 }

end PEqualNP.Outside.L_meta_67452

theorem PEqualNP.Outside.L_meta_67452 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3770531413 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67452.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_67452.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
