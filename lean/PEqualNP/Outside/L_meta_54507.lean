import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54507 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (851325 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [17, 5]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
