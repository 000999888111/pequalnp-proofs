import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230028677192847504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [6, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
