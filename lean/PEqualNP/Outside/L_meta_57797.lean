import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57797 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50337 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩,
      ⟨.and, [6, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩,
      ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [13, 15]⟩], 16⟩
  refine ⟨witness, ?_, ?_, ?_⟩
  · intro gate member
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [witness]
    decide
  · dsimp only [witness]
    decide +kernel
