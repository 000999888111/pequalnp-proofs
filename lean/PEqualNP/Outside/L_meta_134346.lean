import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134346 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2699345022970800810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
