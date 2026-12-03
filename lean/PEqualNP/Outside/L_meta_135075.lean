import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135075 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6289276670684229824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [11]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
