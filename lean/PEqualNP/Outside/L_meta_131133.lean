import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131133 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966922701845311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
