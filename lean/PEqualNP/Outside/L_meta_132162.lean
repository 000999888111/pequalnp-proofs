import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254681172082831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [12]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
