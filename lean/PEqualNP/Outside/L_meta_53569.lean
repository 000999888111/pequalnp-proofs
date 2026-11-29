import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53569 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (848892 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [3, 17]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [13, 19]⟩], 20⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
