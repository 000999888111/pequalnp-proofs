import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139183 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1526743569936723456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
