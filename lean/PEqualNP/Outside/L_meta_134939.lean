import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423055661911889795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [6]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
    (by decide +kernel)
