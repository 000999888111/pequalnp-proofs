import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131103 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574392333705205137 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
