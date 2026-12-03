import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135080 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084956007958612225 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.not, [3]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [14, 1]⟩, ⟨.or, [15, 0]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 13]⟩], 18⟩
    (by decide +kernel)
