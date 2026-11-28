import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53642 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1898235 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨⟨[⟨.or, [0, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [18, 19]⟩], 20⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
