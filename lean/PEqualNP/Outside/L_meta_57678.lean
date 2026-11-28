import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57678 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715561 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
