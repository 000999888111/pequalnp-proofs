import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131177 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15055768730969855460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
