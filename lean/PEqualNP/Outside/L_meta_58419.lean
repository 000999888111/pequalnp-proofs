import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58419 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116922 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [3, 15]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [17, 18]⟩
  ], 19⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩
