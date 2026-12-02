import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131166 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11595903641624753024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
