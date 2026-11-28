import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53581 :
    PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (902959 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨⟨[⟨.or, [0, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
