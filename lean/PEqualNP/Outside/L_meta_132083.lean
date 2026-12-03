import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9006208227455171242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 12]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
