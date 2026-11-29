import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66524

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [12, 2] }, { op := GateOp.or, inputs := [13, 3] }, { op := GateOp.or, inputs := [13, 4] }, { op := GateOp.and, inputs := [14, 8] }, { op := GateOp.and, inputs := [15, 9] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [18, 4] }, { op := GateOp.and, inputs := [19, 6] }, { op := GateOp.or, inputs := [10, 11] }, { op := GateOp.and, inputs := [2, 21] }, { op := GateOp.or, inputs := [7, 10] }, { op := GateOp.and, inputs := [3, 23] }, { op := GateOp.or, inputs := [16, 17] }, { op := GateOp.or, inputs := [25, 20] }, { op := GateOp.or, inputs := [26, 22] }, { op := GateOp.or, inputs := [27, 24] }],
    output := 28 }

end PEqualNP.Outside.L_meta_66524

theorem PEqualNP.Outside.L_meta_66524 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 157270797 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66524.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66524.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
