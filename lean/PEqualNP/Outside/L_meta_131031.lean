import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131031 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152833175382044586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩
    (by decide +kernel)
