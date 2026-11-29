import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58216 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551333 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.and, [6, 7]⟩,
      ⟨.and, [3, 4]⟩,
      ⟨.or, [5, 9]⟩,
      ⟨.or, [1, 10]⟩,
      ⟨.or, [0, 2]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [12, 13]⟩,
      ⟨.or, [11, 14]⟩,
      ⟨.not, [15]⟩,
      ⟨.or, [8, 16]⟩], 17⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
