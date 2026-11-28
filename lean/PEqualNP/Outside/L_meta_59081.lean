import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59081

open PEqualNP.CircuitLowerBounds

-- Accept input zero, the pair one-five, or a hit on two, three, four
-- that is neither a double hit on that triple nor one of the two extra forbidden pairs.
def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 6]⟩,
    ⟨.or, [8, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 12]⟩,
    ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [7, 15]⟩, ⟨.and, [1, 5]⟩,
    ⟨.or, [16, 17]⟩, ⟨.or, [0, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_59081

theorem PEqualNP.Outside.L_meta_59081 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072063 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_59081.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59081.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
