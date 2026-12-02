import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131193 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413061152603915404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [7, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
