import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70368 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961120 (5 * i.val + j.val)) C := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [19] }], output := 21 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide, by decide +kernel⟩
