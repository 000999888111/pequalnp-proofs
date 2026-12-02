import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3723065843473513632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
