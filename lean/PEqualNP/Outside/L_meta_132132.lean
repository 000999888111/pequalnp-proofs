import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132132 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771999557399094033 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 13]⟩, ⟨.not, [12]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
