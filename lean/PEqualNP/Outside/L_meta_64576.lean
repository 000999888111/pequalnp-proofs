import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64576

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [10, 0] }, { op := GateOp.or, inputs := [11, 4] }, { op := GateOp.and, inputs := [12, 5] }, { op := GateOp.or, inputs := [10, 3] }, { op := GateOp.and, inputs := [14, 8] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.and, inputs := [16, 17] }, { op := GateOp.and, inputs := [4, 9] }, { op := GateOp.or, inputs := [13, 15] }, { op := GateOp.or, inputs := [18, 19] }, { op := GateOp.or, inputs := [20, 21] }],
    output := 22 }

end PEqualNP.Outside.L_meta_64576

theorem PEqualNP.Outside.L_meta_64576 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294055 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64576.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_64576.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
