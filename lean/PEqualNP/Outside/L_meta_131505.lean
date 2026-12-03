import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131505 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1369761733560524748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
