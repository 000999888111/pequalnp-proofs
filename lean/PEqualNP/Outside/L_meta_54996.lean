import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54996 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114995 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [15]⟩
  ], 16⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
