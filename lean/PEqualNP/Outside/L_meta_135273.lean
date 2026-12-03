import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135273 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4587757248036011240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
    (by decide +kernel)
