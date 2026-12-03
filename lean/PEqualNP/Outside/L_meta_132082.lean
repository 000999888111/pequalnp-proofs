import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132082 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230563530017315217 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
