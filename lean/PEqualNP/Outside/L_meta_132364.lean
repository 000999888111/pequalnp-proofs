import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132364 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14915058626019162111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
