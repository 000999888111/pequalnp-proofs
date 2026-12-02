import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131143 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935900986109372584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
