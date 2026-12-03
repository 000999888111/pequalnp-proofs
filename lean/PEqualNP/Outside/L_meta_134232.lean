import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8825587183157037248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
