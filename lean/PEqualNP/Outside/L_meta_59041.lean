import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59041

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.not, [17]⟩,
    ⟨.and, [9, 18]⟩,
    ⟨.or, [6, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_59041

theorem PEqualNP.Outside.L_meta_59041 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270683064 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59041.witness, ?_, by decide, ?_⟩
  · intro gate member
    simp only [PEqualNP.Outside.L_meta_59041.witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst gate <;> simp
  · decide +kernel
