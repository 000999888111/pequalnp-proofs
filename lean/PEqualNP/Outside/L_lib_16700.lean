import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16700 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217298316948471876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [7, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 11]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
