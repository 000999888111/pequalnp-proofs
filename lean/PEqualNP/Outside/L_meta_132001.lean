import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132001 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579212801711931289 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
