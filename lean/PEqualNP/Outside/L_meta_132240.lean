import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132240 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (791032993292024520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
