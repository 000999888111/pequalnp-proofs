import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132002 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657613440965852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
