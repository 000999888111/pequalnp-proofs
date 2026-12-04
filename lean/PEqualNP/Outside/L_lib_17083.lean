import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (912727326837440512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [16, 9]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
