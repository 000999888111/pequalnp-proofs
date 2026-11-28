import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53617 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1881073 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨⟨[⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [19, 17]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
