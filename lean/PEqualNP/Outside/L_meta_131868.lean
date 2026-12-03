import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131868 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12393906173367152913 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
