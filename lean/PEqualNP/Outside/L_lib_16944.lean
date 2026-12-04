import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16944 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867513267326305504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 10]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
