import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54336 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (288428 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 10]⟩], 20⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
