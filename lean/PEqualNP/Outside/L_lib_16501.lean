import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16501 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297917469644816383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [8, 15]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
