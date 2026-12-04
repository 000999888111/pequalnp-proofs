import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17098 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230514185357208111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [14, 16]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
