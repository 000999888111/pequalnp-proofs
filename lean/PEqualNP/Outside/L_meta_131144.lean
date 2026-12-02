import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131144 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1121395210027313664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [4, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
