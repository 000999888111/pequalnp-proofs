import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59209 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699835 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 4]⟩,
      ⟨.not, [9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩,
      ⟨.not, [13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [1, 5]⟩,
      ⟨.or, [16, 17]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩
  refine ⟨witness, ?_, ?_, ?_⟩
  · intro gate member
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [witness]
    decide
  · dsimp only [witness]
    decide +kernel
