import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455340549267491071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
