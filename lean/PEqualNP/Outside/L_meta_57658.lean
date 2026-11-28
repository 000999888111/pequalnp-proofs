import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57658 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682303 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [0, 16]⟩], 17⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
