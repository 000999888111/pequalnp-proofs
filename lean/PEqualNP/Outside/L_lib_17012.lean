import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17012 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18390447996961686578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 9]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
