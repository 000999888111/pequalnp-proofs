import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135156 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229718036154742661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [15, 1]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 14]⟩], 18⟩
    (by decide +kernel)
