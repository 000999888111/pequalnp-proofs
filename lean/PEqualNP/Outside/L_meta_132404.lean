import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132404 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373276909975555533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 12]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
