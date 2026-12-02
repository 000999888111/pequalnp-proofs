import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131195 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446626517246022933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
