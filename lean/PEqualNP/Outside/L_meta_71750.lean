import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71750

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [5, 7] }, { op := GateOp.and, inputs := [0, 10] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.and, inputs := [1, 12] }, { op := GateOp.or, inputs := [5, 6] }, { op := GateOp.or, inputs := [7, 14] }, { op := GateOp.or, inputs := [8, 15] }, { op := GateOp.and, inputs := [2, 16] }, { op := GateOp.or, inputs := [5, 9] }, { op := GateOp.and, inputs := [3, 18] }, { op := GateOp.or, inputs := [9, 14] }, { op := GateOp.and, inputs := [4, 20] }, { op := GateOp.or, inputs := [11, 13] }, { op := GateOp.or, inputs := [17, 22] }, { op := GateOp.or, inputs := [19, 23] }, { op := GateOp.or, inputs := [21, 24] }],
    output := 25 }

end PEqualNP.Outside.L_meta_71750

theorem PEqualNP.Outside.L_meta_71750 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495557 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71750.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_71750.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
