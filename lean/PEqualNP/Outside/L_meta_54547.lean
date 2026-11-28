import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54547 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1881588 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
