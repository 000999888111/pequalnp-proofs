import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438689463380650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
