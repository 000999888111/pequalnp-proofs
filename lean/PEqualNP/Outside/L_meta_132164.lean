import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132164 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18143312973086182661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
