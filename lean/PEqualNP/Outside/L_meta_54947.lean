import Mathlib.Tactic.FinCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54947 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (52404 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 6]⟩,
    ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 11]⟩,
    ⟨.not, [12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [14, 15]⟩], 16⟩,
    ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
