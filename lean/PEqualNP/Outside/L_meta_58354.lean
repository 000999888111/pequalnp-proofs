import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58354 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104689 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩], 18⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
