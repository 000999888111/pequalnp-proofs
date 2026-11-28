import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58263 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650040 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
