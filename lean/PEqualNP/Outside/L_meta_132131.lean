import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132131 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411742072888164621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
