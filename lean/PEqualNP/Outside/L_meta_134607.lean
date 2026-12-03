import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134607 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263725131271991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
