import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55012

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [9, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_55012

theorem PEqualNP.Outside.L_meta_55012 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147493 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55012.witness, ?_, by decide, ?_⟩
  · intro gate member
    simp only [PEqualNP.Outside.L_meta_55012.witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h <;> subst gate <;> simp
  · decide +kernel
