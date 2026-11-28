import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57359 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198185 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 11]⟩], 17⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
