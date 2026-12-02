import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131191 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18125224376705810432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
