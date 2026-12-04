import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17213 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2178315783903431680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
