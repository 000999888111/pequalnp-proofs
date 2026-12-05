import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142560 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070682126255615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
