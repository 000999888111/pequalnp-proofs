import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135633 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73592486517617578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
    (by decide +kernel)
