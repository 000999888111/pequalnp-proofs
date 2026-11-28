import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58779 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (276990782 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [1,2]⟩, ⟨.or, [6,3]⟩, ⟨.or, [7,5]⟩, ⟨.not, [8]⟩,
    ⟨.and, [9,4]⟩, ⟨.and, [2,1]⟩, ⟨.or, [10,11]⟩, ⟨.and, [3,6]⟩,
    ⟨.or, [12,13]⟩, ⟨.or, [0,5]⟩, ⟨.and, [15,7]⟩, ⟨.or, [14,16]⟩,
    ⟨.and, [5,0]⟩, ⟨.or, [17,18]⟩], 19⟩
  refine ⟨c, ?_, by decide, ?_⟩
  · intro g hg
    simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [c]
    decide +kernel
