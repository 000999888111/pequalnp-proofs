import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131134 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700276884679328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 12]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
