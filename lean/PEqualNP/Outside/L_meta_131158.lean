import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131158 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5623390651613323424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
