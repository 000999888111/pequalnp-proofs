import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64528

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [1, 2] }, { op := GateOp.or, inputs := [10, 3] }, { op := GateOp.or, inputs := [11, 0] }, { op := GateOp.and, inputs := [12, 6] }, { op := GateOp.and, inputs := [11, 7] }, { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.or, inputs := [15, 4] }, { op := GateOp.and, inputs := [16, 5] }, { op := GateOp.and, inputs := [3, 8] }, { op := GateOp.and, inputs := [4, 9] }, { op := GateOp.or, inputs := [13, 14] }, { op := GateOp.or, inputs := [20, 17] }, { op := GateOp.or, inputs := [21, 18] }, { op := GateOp.or, inputs := [22, 19] }],
    output := 23 }

end PEqualNP.Outside.L_meta_64528

theorem PEqualNP.Outside.L_meta_64528 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18291907 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64528.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_64528.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
