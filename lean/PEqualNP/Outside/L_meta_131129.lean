import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131129 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17846357604329648047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
