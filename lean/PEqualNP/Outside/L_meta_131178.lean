import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131178 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15119094125984534543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
