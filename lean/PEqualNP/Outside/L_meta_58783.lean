import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58783

open PEqualNP.CircuitLowerBounds

-- The complement is the union of the pairs {4,b} with b ∈ {1,2,3,5},
-- the pairs {2,b} with b ∈ {0,1}, and the singletons {3}, {5}.
-- On the nonempty promise, the last case is absence of 0,1,2,4
-- together with absence of the pair {3,5}.
private def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 1]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [4, 12]⟩,
    ⟨.and, [3, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [9, 11]⟩,
    ⟨.or, [16, 17]⟩, ⟨.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_58783

theorem PEqualNP.Outside.L_meta_58783 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007035 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  -- Finite replay pattern from L_meta_24157.lean at 78f31afc1957bab2605d69919c291433c8eafe9c.
  refine ⟨PEqualNP.Outside.L_meta_58783.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58783.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
