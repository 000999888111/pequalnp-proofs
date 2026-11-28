import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53596 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (908271 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [19, 4]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
