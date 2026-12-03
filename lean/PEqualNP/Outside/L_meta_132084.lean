import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132084 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987941995098395840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
