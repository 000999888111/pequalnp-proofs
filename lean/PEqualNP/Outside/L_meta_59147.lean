import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59147 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376636 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4, 5]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [1, 8]⟩,
      ⟨.and, [2, 3]⟩,
      ⟨.or, [5, 10]⟩,
      ⟨.or, [1, 11]⟩,
      ⟨.or, [0, 8]⟩,
      ⟨.and, [12, 13]⟩,
      ⟨.not, [14]⟩,
      ⟨.and, [9, 15]⟩,
      ⟨.or, [7, 16]⟩], 17⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
