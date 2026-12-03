import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131180 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15403859572246773760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
