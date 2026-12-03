import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132528 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608477256319135980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
