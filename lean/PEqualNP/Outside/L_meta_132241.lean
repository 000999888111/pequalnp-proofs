import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132241 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4480419402607328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
