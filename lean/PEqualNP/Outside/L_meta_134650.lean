import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134650 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (358795597919746810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
