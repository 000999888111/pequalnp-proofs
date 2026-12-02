import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17135916806524567947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
