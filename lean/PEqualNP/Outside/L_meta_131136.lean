import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131136 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432334754767439631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
