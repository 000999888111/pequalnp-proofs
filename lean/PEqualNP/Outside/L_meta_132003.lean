import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16638234375054344706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
