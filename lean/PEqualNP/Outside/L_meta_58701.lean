import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58701 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585276 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩,
       ⟨.and, [1, 3]⟩,
       ⟨.or, [3, 5]⟩,
       ⟨.or, [2, 8]⟩,
       ⟨.and, [0, 9]⟩,
       ⟨.or, [5, 10]⟩,
       ⟨.or, [4, 11]⟩,
       ⟨.and, [9, 12]⟩,
       ⟨.and, [6, 12]⟩,
       ⟨.or, [7, 13]⟩,
       ⟨.or, [0, 15]⟩,
       ⟨.not, [16]⟩,
       ⟨.or, [14, 17]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
