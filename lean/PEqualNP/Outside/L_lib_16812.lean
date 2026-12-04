import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13310441684239646780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
