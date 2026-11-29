import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_139 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 13 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (295 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((295 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨⟨[⟨.or, [0,1]⟩, ⟨.or, [5,6]⟩, ⟨.or, [4,6]⟩, ⟨.and, [1,10]⟩, ⟨.and, [2,9]⟩, ⟨.or, [2,5]⟩, ⟨.or, [3,7]⟩, ⟨.or, [11,14]⟩, ⟨.or, [0,13]⟩, ⟨.and, [8,9]⟩, ⟨.or, [4,17]⟩, ⟨.or, [12,15]⟩, ⟨.and, [16,18]⟩], 20⟩, ?_, by decide, by decide, ⟨19, by decide, by decide, by decide⟩⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
