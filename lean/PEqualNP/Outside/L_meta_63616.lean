import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63616

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 4] }, { op := GateOp.or, inputs := [10, 0] }, { op := GateOp.or, inputs := [11, 3] }, { op := GateOp.and, inputs := [6, 12] }, { op := GateOp.or, inputs := [10, 1] }, { op := GateOp.and, inputs := [7, 14] }, { op := GateOp.or, inputs := [3, 4] }, { op := GateOp.and, inputs := [8, 16] }, { op := GateOp.or, inputs := [5, 13] }, { op := GateOp.or, inputs := [18, 15] }, { op := GateOp.or, inputs := [19, 17] }],
    output := 20 }

end PEqualNP.Outside.L_meta_63616

theorem PEqualNP.Outside.L_meta_63616 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096419 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_63616.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_63616.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
