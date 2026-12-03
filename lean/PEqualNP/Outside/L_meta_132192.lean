import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132192 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216079164215328773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
