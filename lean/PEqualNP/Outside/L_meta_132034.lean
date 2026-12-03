import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132034 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294091952672964615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
