import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64906

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1,2] }, { op := GateOp.or, inputs := [10,3] }, { op := GateOp.or, inputs := [7,8] }, { op := GateOp.or, inputs := [6,12] }, { op := GateOp.and, inputs := [11,13] }, { op := GateOp.or, inputs := [0,3] }, { op := GateOp.or, inputs := [5,6] }, { op := GateOp.and, inputs := [15,16] }, { op := GateOp.or, inputs := [5,9] }, { op := GateOp.and, inputs := [4,18] }, { op := GateOp.or, inputs := [14,17] }, { op := GateOp.or, inputs := [20,19] }],
    output := 21 }

end PEqualNP.Outside.L_meta_64906

theorem PEqualNP.Outside.L_meta_64906 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332099 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64906.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_64906.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
