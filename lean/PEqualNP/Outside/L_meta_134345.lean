import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134345 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10055891272772474325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
