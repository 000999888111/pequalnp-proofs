import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131194 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443141247551353615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
