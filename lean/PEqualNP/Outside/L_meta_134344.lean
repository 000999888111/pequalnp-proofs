import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134344 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13905662094947822250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
