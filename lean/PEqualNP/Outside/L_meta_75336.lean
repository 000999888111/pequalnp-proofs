import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75336 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33533155 (5 * i.val + j.val)) C := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 17] }], output := 20 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide, by decide +kernel⟩
