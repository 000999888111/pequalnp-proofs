import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_141540 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18446462603019943936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
