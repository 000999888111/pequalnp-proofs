import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16997 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152704661908585176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 13]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
