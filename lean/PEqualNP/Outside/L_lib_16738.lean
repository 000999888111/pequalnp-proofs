import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16738 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692951690955192460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [16, 13]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
