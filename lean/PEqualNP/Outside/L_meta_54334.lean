import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54334 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (288366 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [19, 16]⟩], 20⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
