import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132405 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12460524401540728695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
