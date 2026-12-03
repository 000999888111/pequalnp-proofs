import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132194 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428798948471746581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
