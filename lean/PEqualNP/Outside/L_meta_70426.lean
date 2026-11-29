import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70426

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 3] }, { op := GateOp.or, inputs := [4, 10] }, { op := GateOp.and, inputs := [5, 11] }, { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.or, inputs := [4, 13] }, { op := GateOp.and, inputs := [6, 14] }, { op := GateOp.not, inputs := [10] }, { op := GateOp.and, inputs := [7, 16] }, { op := GateOp.or, inputs := [3, 4] }, { op := GateOp.or, inputs := [12, 15] }, { op := GateOp.and, inputs := [8, 18] }, { op := GateOp.or, inputs := [17, 19] }, { op := GateOp.or, inputs := [20, 21] }],
    output := 22 }

end PEqualNP.Outside.L_meta_70426

theorem PEqualNP.Outside.L_meta_70426 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029827 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70426.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_70426.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
