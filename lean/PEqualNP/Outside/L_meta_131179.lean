import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131179 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15384531076412100848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
