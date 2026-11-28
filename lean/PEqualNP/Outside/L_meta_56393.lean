import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56393 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17073 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4,5]⟩, ⟨.or, [0,6]⟩, ⟨.or, [1,3]⟩, ⟨.or, [7,8]⟩,
      ⟨.and, [7,8]⟩, ⟨.and, [9,2]⟩, ⟨.or, [10,11]⟩, ⟨.not, [12]⟩,
      ⟨.or, [0,1]⟩, ⟨.or, [14,2]⟩, ⟨.and, [13,15]⟩], 16⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
