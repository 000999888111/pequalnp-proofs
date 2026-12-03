import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132257 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070710929418944472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
