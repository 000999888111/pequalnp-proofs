import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58876 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180786 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [13, 6]⟩, ⟨.not, [14]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [19, 18]⟩], 20⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
