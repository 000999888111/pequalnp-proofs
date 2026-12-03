import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135511 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987461877519769519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [11, 0]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [16, 16]⟩], 17⟩
    (by decide +kernel)
