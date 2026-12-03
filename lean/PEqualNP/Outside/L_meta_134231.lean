import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134231 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3650994331543731200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
