import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132403 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48606849264017160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [6]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
