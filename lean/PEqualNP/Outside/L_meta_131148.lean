import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131148 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1293472075463262208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
