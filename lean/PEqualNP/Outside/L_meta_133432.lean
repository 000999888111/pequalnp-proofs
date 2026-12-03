import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_133432 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1069615505705098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
