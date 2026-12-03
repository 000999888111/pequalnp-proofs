import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134480 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18264067929056411907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [6]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
