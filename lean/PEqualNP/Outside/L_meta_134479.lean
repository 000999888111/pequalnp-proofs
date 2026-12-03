import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134479 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424190478625862579 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
