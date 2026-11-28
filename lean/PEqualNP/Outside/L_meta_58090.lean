import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58090 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4343983 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [13, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [8, 16]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
