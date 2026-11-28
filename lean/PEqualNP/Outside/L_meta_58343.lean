import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58343 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277057214 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [13, 17]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
