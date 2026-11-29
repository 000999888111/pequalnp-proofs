import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59066 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274876858 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.not, [18]⟩
  ], 19⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by decide⟩
  · decide
  · decide
