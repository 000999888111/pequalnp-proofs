import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57993 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182064 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [16, 14]⟩,
    ⟨.or, [17, 15]⟩
  ], 18⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
