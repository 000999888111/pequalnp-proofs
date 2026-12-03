import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134582 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277982475209932 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
