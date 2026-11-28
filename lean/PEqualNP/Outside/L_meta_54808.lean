import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54808 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072183 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 14]⟩], 15⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
