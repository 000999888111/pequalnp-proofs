import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16472 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835715861402099880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [16, 13]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
