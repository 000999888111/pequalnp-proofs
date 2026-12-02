import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_131049 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12374672639490893875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [⟨GateOp.and, [0, 4]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.not, [10]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [14, 15]⟩],
      output := 16 }
  decide +kernel
