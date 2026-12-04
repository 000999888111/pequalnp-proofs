import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16873 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18083359904274296591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨({
    gates := [
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 3] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 3] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 1] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 6] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [2] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 7] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 10] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 4] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [11] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 14] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 9] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 16] }
    ],
    output := 17
  } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    have hidx : PEqualNP.MetaComplexity.tableIndex x =
        (if x 0 = true then 1 else 0) + (if x 1 = true then 2 else 0) +
        (if x 2 = true then 4 else 0) + (if x 3 = true then 8 else 0) +
        (if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0) := by
      rw [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
      rfl
    dsimp only
    rw [hof, hidx]
    generalize x 0 = b0
    generalize x 1 = b1
    generalize x 2 = b2
    generalize x 3 = b3
    generalize x 4 = b4
    generalize x 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
