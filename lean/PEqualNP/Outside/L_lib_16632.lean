import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16632 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18306662258485034236 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 4]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 10]⟩], 17⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
