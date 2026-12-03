import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132575 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339070221370982493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
