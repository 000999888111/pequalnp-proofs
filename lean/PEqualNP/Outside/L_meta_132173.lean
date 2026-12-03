import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132173 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919132902608792800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
