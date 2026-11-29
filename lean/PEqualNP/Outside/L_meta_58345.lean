import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58345 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071153 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 15]⟩, ⟨.not, [17]⟩], 18⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
