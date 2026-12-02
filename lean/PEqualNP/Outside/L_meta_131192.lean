import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131192 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375586996540124943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
