import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_133168 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573858715981120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨GateOp.and, [1, 2]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.and, [0, 2]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.and, [4, 9]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [10, 14]⟩,
      ⟨GateOp.not, [13]⟩,
      ⟨GateOp.and, [12, 16]⟩,
      ⟨GateOp.and, [15, 17]⟩], 18⟩
    (by decide +kernel)
