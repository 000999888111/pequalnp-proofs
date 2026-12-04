import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139212 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (796866699999357640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
