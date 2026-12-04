import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139264 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18421975047387783347 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
