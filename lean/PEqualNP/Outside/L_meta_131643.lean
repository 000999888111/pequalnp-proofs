import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131643 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682048566874385624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
