import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132130 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4299529169886824448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
