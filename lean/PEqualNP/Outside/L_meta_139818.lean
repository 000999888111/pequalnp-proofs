import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_139818 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18446744000695107566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 12]⟩], 13⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
