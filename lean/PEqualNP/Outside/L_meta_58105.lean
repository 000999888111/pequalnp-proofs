import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58105 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4377786 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
