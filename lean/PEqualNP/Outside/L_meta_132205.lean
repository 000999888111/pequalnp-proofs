import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132205 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095232547564006058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
