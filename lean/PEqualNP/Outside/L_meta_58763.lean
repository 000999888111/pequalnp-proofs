import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58763 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274878142 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 5]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.or, [3, 7]⟩,
      ⟨.or, [2, 8]⟩,
      ⟨.or, [1, 9]⟩,
      ⟨.and, [1, 2]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [12, 13]⟩,
      ⟨.or, [11, 14]⟩,
      ⟨.not, [15]⟩,
      ⟨.and, [10, 16]⟩], 17⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
