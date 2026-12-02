import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131190 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17935859228828482559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 14]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
