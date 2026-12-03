import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131865 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444623390539542591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
