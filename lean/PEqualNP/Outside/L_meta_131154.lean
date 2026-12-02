import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131154 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745376387380936944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
