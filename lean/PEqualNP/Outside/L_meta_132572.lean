import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467603005006921935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
