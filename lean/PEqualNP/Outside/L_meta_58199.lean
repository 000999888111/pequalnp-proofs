import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58199 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799676 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [0,2]⟩, ⟨.not, [6]⟩, ⟨.and, [7,1]⟩, ⟨.or, [1,3]⟩,
    ⟨.not, [9]⟩, ⟨.and, [10,2]⟩, ⟨.or, [8,11]⟩, ⟨.and, [3,0]⟩,
    ⟨.or, [12,13]⟩, ⟨.or, [4,5]⟩, ⟨.or, [0,3]⟩, ⟨.and, [15,16]⟩,
    ⟨.or, [14,17]⟩], 18⟩
  refine ⟨c, ?_, by decide, ?_⟩
  · intro g hg
    simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [c]
    decide +kernel
