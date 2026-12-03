import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131520 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229959547310342272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [10]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
