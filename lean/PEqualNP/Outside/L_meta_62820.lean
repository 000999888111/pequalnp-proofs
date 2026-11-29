import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62820

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1,2] }, { op := GateOp.or, inputs := [3,4] }, { op := GateOp.or, inputs := [10,0] }, { op := GateOp.or, inputs := [6,7] }, { op := GateOp.and, inputs := [12,13] }, { op := GateOp.or, inputs := [10,11] }, { op := GateOp.and, inputs := [15,5] }, { op := GateOp.and, inputs := [11,8] }, { op := GateOp.or, inputs := [14,16] }, { op := GateOp.or, inputs := [18,17] }],
    output := 19 }

end PEqualNP.Outside.L_meta_62820

theorem PEqualNP.Outside.L_meta_62820 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739494 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62820.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_62820.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
