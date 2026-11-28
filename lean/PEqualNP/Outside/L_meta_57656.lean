import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57656 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682283 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 4]⟩,
      ⟨.or, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [8, 10]⟩,
      ⟨.and, [9, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [12, 16]⟩], 17⟩
  refine ⟨witness, ?_, ?_, ?_⟩
  · intro gate member
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [witness]
    decide
  · dsimp only [witness]
    decide +kernel
