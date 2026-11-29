import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62387

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [3, 2] }, { op := GateOp.or, inputs := [10, 1] }, { op := GateOp.and, inputs := [6, 11] }, { op := GateOp.or, inputs := [10, 0] }, { op := GateOp.and, inputs := [13, 5] }, { op := GateOp.and, inputs := [3, 7] }, { op := GateOp.and, inputs := [4, 8] }, { op := GateOp.or, inputs := [14, 15] }, { op := GateOp.or, inputs := [16, 17] }, { op := GateOp.or, inputs := [12, 18] }],
    output := 19 }

end PEqualNP.Outside.L_meta_62387

theorem PEqualNP.Outside.L_meta_62387 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8621121 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62387.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_62387.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
