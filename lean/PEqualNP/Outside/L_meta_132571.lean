import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132571 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948890868976230572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [7, 15]⟩], 16⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
