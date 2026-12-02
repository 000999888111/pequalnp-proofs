import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_131096 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340223628545381632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [15, 16]⟩],
      output := 17 }
  decide +kernel
