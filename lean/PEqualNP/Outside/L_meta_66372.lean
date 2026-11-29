import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66372

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 3] }, { op := GateOp.or, inputs := [12, 4] }, { op := GateOp.or, inputs := [8, 9] }, { op := GateOp.or, inputs := [14, 10] }, { op := GateOp.and, inputs := [13, 15] }, { op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [17, 4] }, { op := GateOp.or, inputs := [18, 5] }, { op := GateOp.or, inputs := [7, 8] }, { op := GateOp.and, inputs := [19, 20] }, { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.or, inputs := [22, 3] }, { op := GateOp.or, inputs := [6, 11] }, { op := GateOp.and, inputs := [23, 24] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [26, 4] }, { op := GateOp.or, inputs := [6, 9] }, { op := GateOp.and, inputs := [27, 28] }, { op := GateOp.or, inputs := [16, 21] }, { op := GateOp.or, inputs := [30, 25] }, { op := GateOp.or, inputs := [31, 29] }],
    output := 32 }

end PEqualNP.Outside.L_meta_66372

theorem PEqualNP.Outside.L_meta_66372 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6978697129 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66372.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66372.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
