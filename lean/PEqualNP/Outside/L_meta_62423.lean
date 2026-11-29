import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62423

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 3] }, { op := GateOp.or, inputs := [10, 0] }, { op := GateOp.or, inputs := [5, 6] }, { op := GateOp.and, inputs := [11, 12] }, { op := GateOp.or, inputs := [10, 1] }, { op := GateOp.and, inputs := [14, 7] }, { op := GateOp.and, inputs := [4, 8] }, { op := GateOp.or, inputs := [13, 15] }, { op := GateOp.or, inputs := [16, 17] }],
    output := 18 }

end PEqualNP.Outside.L_meta_62423

theorem PEqualNP.Outside.L_meta_62423 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625283 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62423.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_62423.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
