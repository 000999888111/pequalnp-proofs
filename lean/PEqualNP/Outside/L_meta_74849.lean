import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74849

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [0, 9] }, { op := GateOp.or, inputs := [6, 8] }, { op := GateOp.and, inputs := [1, 11] }, { op := GateOp.or, inputs := [5, 8] }, { op := GateOp.and, inputs := [2, 13] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.and, inputs := [3, 15] }, { op := GateOp.or, inputs := [5, 7] }, { op := GateOp.and, inputs := [4, 17] }, { op := GateOp.or, inputs := [10, 12] }, { op := GateOp.or, inputs := [14, 19] }, { op := GateOp.or, inputs := [16, 20] }, { op := GateOp.or, inputs := [18, 21] }, { op := GateOp.not, inputs := [22] }],
    output := 23 }

end PEqualNP.Outside.L_meta_74849

theorem PEqualNP.Outside.L_meta_74849 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28105391 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74849.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_74849.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
