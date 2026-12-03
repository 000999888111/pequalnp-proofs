import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134305 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529410973892481626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [16, 13]⟩], 17⟩
    (by decide +kernel)
