import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446198966027161658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [9, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
    (by decide +kernel)
