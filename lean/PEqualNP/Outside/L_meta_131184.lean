import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131184 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16735623471882887372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
