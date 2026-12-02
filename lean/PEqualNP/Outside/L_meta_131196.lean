import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131196 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691038021681859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
