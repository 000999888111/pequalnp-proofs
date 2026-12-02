import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131149 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2391593869542163796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
