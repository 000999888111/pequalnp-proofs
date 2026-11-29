import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66708

open PEqualNP.CircuitLowerBounds

def W : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 4] }, { op := GateOp.or, inputs := [6, 8] }, { op := GateOp.and, inputs := [12, 13] }, { op := GateOp.or, inputs := [6, 7] }, { op := GateOp.or, inputs := [15, 10] }, { op := GateOp.and, inputs := [5, 16] }, { op := GateOp.or, inputs := [6, 9] }, { op := GateOp.and, inputs := [1, 18] }, { op := GateOp.or, inputs := [0, 3] }, { op := GateOp.and, inputs := [20, 7] }, { op := GateOp.or, inputs := [9, 10] }, { op := GateOp.and, inputs := [2, 22] }, { op := GateOp.or, inputs := [14, 17] }, { op := GateOp.or, inputs := [24, 19] }, { op := GateOp.or, inputs := [25, 21] }, { op := GateOp.or, inputs := [26, 23] }, { op := GateOp.or, inputs := [27, 11] }],
    output := 28 }

end PEqualNP.Outside.L_meta_66708

theorem PEqualNP.Outside.L_meta_66708 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55390734951 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66708.W, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66708.W]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
