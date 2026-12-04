import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17237 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (5765262892666646254 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 8]⟩,
    ⟨.or, [16, 13]⟩], 17⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
