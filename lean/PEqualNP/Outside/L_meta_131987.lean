import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131987 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867447383218598434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
