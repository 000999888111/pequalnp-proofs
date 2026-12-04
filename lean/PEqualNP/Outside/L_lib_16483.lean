import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16483 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302309953995473071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [13, 3]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
