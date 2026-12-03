import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134826 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11718972231110397711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
    (by decide +kernel)
