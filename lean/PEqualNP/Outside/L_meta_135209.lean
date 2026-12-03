import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889335261033365555 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
    (by decide +kernel)
