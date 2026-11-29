import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70176

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [3, 4] }, { op := GateOp.not, inputs := [1] }, { op := GateOp.and, inputs := [5, 11] }, { op := GateOp.and, inputs := [10, 6] }, { op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [14, 3] }, { op := GateOp.and, inputs := [15, 7] }, { op := GateOp.and, inputs := [4, 8] }, { op := GateOp.or, inputs := [12, 13] }, { op := GateOp.or, inputs := [16, 17] }, { op := GateOp.or, inputs := [18, 19] }],
    output := 20 }

end PEqualNP.Outside.L_meta_70176

theorem PEqualNP.Outside.L_meta_70176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768961 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70176.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_70176.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
