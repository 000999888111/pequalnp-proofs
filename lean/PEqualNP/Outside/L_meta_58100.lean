import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58100 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345532 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
