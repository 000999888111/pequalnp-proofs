import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17258 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12369139677803581196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [13, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 12]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
