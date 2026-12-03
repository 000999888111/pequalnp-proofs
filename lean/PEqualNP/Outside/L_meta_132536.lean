import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132536 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149409936902401 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
